// WheelMouse.asi - BioShock 2 (2010, Steam exe): open the plasmid / weapon wheel with a held key and pick a slice with the MOUSE.
// No controller and no XInput emulation. Needs Ultimate ASI Loader (any of its names) next to Bioshock2.exe.
//
// How it works (all of it was proven in the WheelProbe experiment ASI):
//   * Three hooks, installed only if the exe bytes at each address match the expected Steam build:
//       UObject::ProcessEvent  - watches script calls; its HUD PostRender call drives our once-per-frame tick
//       call-function-by-name  - learns the game's own command path; also lets us rewrite stick commands of a real pad
//       UObject::CallFunction  - learns the HUD Flash movie object (used for the two wheel fixes below)
//   * Hold the wheel key  -> we run the console command OpenAbilityMenu / OpenWeaponMenu on the PlayerController.
//     While held, the mouse moves a pointer inside the wheel; its direction is written as a virtual right stick.
//     Release the key       -> we run CloseAbilityMenu / CloseWeaponMenu (the highlighted slice is chosen).
//   * Fix 1 (plasmid wheel opened twice in a row sometimes did not open): before reopening the plasmid wheel we call the HUD movie's
//     own ResetAbilityMenu, so its internal "already open" flags are clear.
//   * Fix 2 (the wheel's drawing vanished after a few seconds): the HUD's top bar has a fade timer that, when it ends, hides the
//     whole hands-icon area including the open wheel. While a wheel is open we show the OTHER wheel's top bar every KeepAliveMs.
//   * MouseFixKey: the first press after a save loads removes the game's mouse acceleration / smoothing (once per load).
//   * InjectBioAmmoKey: one press = one "InjectBioAmmo" command (what the game's own bind runs).
//   If anything does not match or throws, the mod switches itself off and the game runs as if it were not installed.
//
// Build: build_wheelmouse.bat (32-bit, Visual Studio). Settings: WheelMouse.ini next to the .asi (re-read every time a wheel opens).

#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>
#include <stdarg.h>
#include <math.h>

#define WHEELMOUSE_VERSION "1.1.0"

#define IMG_BASE        0x10900000u
#define A_PROCESSEVENT  0x10D246D0u
#define A_CBN           0x10CFDB10u     // call-function-by-name (runs a console command such as "OpenAbilityMenu")
#define A_CALLFUNC      0x10D252A0u     // UObject::CallFunction (script code calling a function)
#define A_GNAMES_DATA   0x119AD368u
#define A_GNAMES_NUM    0x119AD36Cu
#define NAME_OFFSET     0x1C
#define NAMEENTRY_STR   0x10

// PC prompts
#define A_QUEUECALL     0x10A20930u     // queues a call to a method of a Flash movie: (movie, method, format, ...)
#define A_RUNCALL       0x10A1F6F0u     // runs a queued call: this = movie, (method name, arguments)
#define A_GETTEXTNAME   0x10DA8EC0u     // text field: name of its variable
#define A_SETTEXT       0x10DA89E0u     // text field: set text
#define A_SETVISIBLE    0x10D79DB0u     // any Flash object: show / hide
#define A_VT_SPRITE     0x114ED834u     // function tables of the two Flash classes
#define A_VT_TEXT       0x114EF504u
#define A_ENGINE        0x1183F600u     // the engine object
static const BYTE PRO_QC[13]  = { 0x64,0xA1,0x00,0x00,0x00,0x00,0x6A,0xFF,0x68,0xDC,0x71,0x31,0x11 };
static const BYTE PRO_RC[13]  = { 0x64,0xA1,0x00,0x00,0x00,0x00,0x6A,0xFF,0x68,0x9B,0x6F,0x31,0x11 };
static const BYTE PRO_GTN[11] = { 0x8B,0x81,0x84,0x00,0x00,0x00,0x83,0xC0,0x20,0x80,0x38 };
static const BYTE PRO_ST[14]  = { 0x55,0x8B,0xEC,0x53,0x56,0x8B,0xD9,0x80,0xBB,0xBC,0x00,0x00,0x00,0xFF };
static const BYTE PRO_SV[9]   = { 0x55,0x8B,0xEC,0x8A,0x45,0x08,0x88,0x41,0x6E };

static const BYTE PRO_PE[9]   = { 0x55,0x8B,0xEC,0x64,0xA1,0x00,0x00,0x00,0x00 };
static const BYTE PRO_CBN[10] = { 0x55,0x8B,0xEC,0x6A,0xFF,0x68,0xD8,0x4A,0x33,0x11 };
static const BYTE PRO_CF[10]  = { 0x55,0x8B,0xEC,0x6A,0xFF,0x68,0xB8,0x7A,0x33,0x11 };

// stick variables inside the PlayerController (offsets found by calibration in the probe; same game build, same layout)
// and what the game itself stores for a stick position: value = sign * (1.2903 * |v| - 0.2903), 0 inside the dead zone
static const int   OFF_X[2] = { 0x5ec, 0x5f4 };
static const int   OFF_Y[2] = { 0x5e8, 0x5f8 };
static const float STICK_SLOPE = 1.2903f, STICK_ICPT = -0.2903f;

// ------------------------------------------------------------------ globals
static HMODULE g_self = 0;
static char    g_dir[MAX_PATH], g_ini[MAX_PATH], g_logPath[MAX_PATH];
static CRITICAL_SECTION g_cs;
static LARGE_INTEGER g_qf, g_q0;
static int     g_logOn = 0;
static volatile LONG g_dead = 0;         // set after an exception: the mod does nothing any more
static volatile int  g_injecting = 0;    // 1 while one of OUR calls is running (our hooks ignore it)

static DWORD g_trPE = 0, g_trCF = 0, g_trCBN = 0;     // trampolines = the original functions

// learned from the game
static void* g_pc = 0;                   // ShockPlayerController
static void* g_cbnAr = 0; static void* g_cbnExec = 0;
static volatile int g_cbnReady = 0, g_cbnFromStick = 0;
static double g_lastStickCmd = -1e9;     // when the game itself last sent a stick command (only while a real controller is connected)
static void* g_hud = 0; static void* g_notHud = 0; static DWORD g_notHudName = 0;     // ShockHUD (its PostRender drives the tick)
static void* g_movHud = 0; static void* g_movCMV = 0;  // the HUD Flash movie and its CallMethodVoid function
static void* g_ccSelf = 0; static void* g_ccFnP = 0; static double g_ccAt = 0.0;   // how the game itself calls ConsoleCommand
static void* g_tickFn = 0; static volatile LONG g_tickN = 0;                       // a per-frame world function (tells us the world is running)

typedef unsigned int u32;
// PC prompts
static int   g_prOn = 1, g_prX = 0, g_prY = 0;         // settings
static volatile LONG g_prDead = 1;                     // 1 = this part is off (not found, or it failed); the wheels do not depend on it
static DWORD g_trCall = 0;                             // trampoline = the original "run a queued HUD call" function
static CRITICAL_SECTION g_pcs;
enum { P_HEALTH = 0, P_EVE, P_ABILITY, P_WEAPON, P_COUNT };
static const char* P_VAR[P_COUNT] = { "RadialUseHealthText", "RadialUseEveText", "SelectAbilityText", "SelectWeaponText" };
static char  g_prIcon[P_COUNT][64];                    // what goes in front of the text
static int   g_prMode[P_COUNT];                        // 0 = the game's own prompt (controller button), 1 = key icon + text, 2 = hide the line
static char  g_prText[P_COUNT][200];                   // the game's own text, remembered the first time it is seen
static const char* g_prStep = "";                        // what is being done right now, for an error message
static volatile LONG g_prHits = 0;                     // text fields handled for this wheel, for the log
static int    g_prBuilt = 0, g_prTouched = 0; static double g_prNext = 0.0;

// virtual stick
static volatile int   g_ovActive = 0; static volatile float g_ovX = 0.0f, g_ovY = 0.0f;
static int g_directSteer = 0;

// mouse
static volatile LONG g_mdx = 0, g_mdy = 0;
static volatile LONG g_cx = -100000, g_cy = -100000;

// settings (WheelMouse.ini)
static int   g_keyA = 0, g_keyW = 0, g_mfKey = 0, g_ibKey = 0;
static int   g_steerDelay = 0, g_holdDelay = 0, g_invertY = 0;
static float g_sens = 0.005f, g_mDead = 0.25f, g_ptrR = 1.25f, g_bkDeg = 4.0f;
static const float g_defl = 1.0f;          // stick strength once past the dead zone: the game picks the slice by direction, so always full
static int   g_preReset = 1, g_kaMs = 1000;

// state
static int    g_state = 0;               // 0 = idle, 1 = plasmid wheel open (by us), 2 = weapon wheel open (by us)
static int    g_lastWheel = 0;           // 1 = plasmid, 2 = weapon: the wheel opened last (by the game or by us)
static double g_tOpen = 0.0, g_lastTick = 0.0, g_kaLast = 0.0;
static bool   g_wasA = false, g_wasW = false;
static int    g_pend = 0; static double g_pendAt = 0.0;     // HoldDelayMs: wheel requested, waiting for the key to have been held long enough
static float  g_mvx = 0.0f, g_mvy = 0.0f, g_bkAng = 0.0f; static int g_bkHave = 0;
static int    g_inTick = 0;
static int    g_mfArmed = 0; static double g_mfArmAt = 0.0;
static bool   g_ibWas = false; static LONG g_ibLastN = 0; static double g_ibRunAt = 0.0;

static double NowMs() { LARGE_INTEGER t; QueryPerformanceCounter(&t); return (double)(t.QuadPart - g_q0.QuadPart) * 1000.0 / (double)g_qf.QuadPart; }

// ------------------------------------------------------------------ log (off by default; problems that stop the mod are always written)
static void LogV(const char* fmt, va_list ap)
{
    char line[400];
    int n = _vsnprintf(line, sizeof(line) - 40, fmt, ap);
    if (n < 0) n = (int)sizeof(line) - 40;
    char stamp[32]; int sn = _snprintf(stamp, sizeof(stamp), "[%9.1f] ", NowMs());
    if (sn < 0) sn = 0;
    line[n++] = '\r'; line[n++] = '\n'; line[n] = 0;
    EnterCriticalSection(&g_cs);
    FILE* f = fopen(g_logPath, "ab");
    if (f) { fwrite(stamp, 1, sn, f); fwrite(line, 1, n, f); fclose(f); }
    LeaveCriticalSection(&g_cs);
}
static void Log(const char* fmt, ...)
{
    static volatile LONG lines = 0;
    if (!g_logOn || InterlockedIncrement(&lines) > 2000) return;
    va_list ap; va_start(ap, fmt); LogV(fmt, ap); va_end(ap);
}
static void LogAlways(const char* fmt, ...)
{
    static volatile LONG lines = 0;
    if (InterlockedIncrement(&lines) > 50) return;
    va_list ap; va_start(ap, fmt); LogV(fmt, ap); va_end(ap);
}

// ------------------------------------------------------------------ names (guarded reads)
static int NameFromIndex(DWORD idx, DWORD num, char* out, int n)
{
    int ok = 0; out[0] = 0;
    __try {
        DWORD* arr = *(DWORD**)A_GNAMES_DATA;
        DWORD  cnt = *(DWORD*)A_GNAMES_NUM;
        if (arr && idx < 0x1000000u && (cnt == 0 || cnt > 0x1000000u || idx < cnt)) {
            const BYTE* e = (const BYTE*)arr[idx];
            if (e) {
                const WCHAR* w = (const WCHAR*)(e + NAMEENTRY_STR);
                int i = 0;
                for (; i < n - 14 && w[i]; i++) {
                    if (w[i] < 32 || w[i] > 126) { i = -1; break; }
                    out[i] = (char)w[i];
                }
                if (i > 0) {
                    out[i] = 0;
                    if (num > 0) _snprintf(out + i, 12, "_%u", num - 1);
                    ok = 1;
                }
            }
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) { ok = 0; }
    if (!ok) strcpy(out, "?");
    return ok;
}

static int NameOfObj(const void* obj, char* out, int n)
{
    DWORD idx = 0, num = 0; int ok = 0;
    __try {
        const BYTE* p = (const BYTE*)obj;
        if (p) { idx = *(const DWORD*)(p + NAME_OFFSET); num = *(const DWORD*)(p + NAME_OFFSET + 4); ok = 1; }
    } __except (EXCEPTION_EXECUTE_HANDLER) { ok = 0; }
    if (!ok) { strcpy(out, "?"); return 0; }
    return NameFromIndex(idx, num, out, n);
}

static bool Readable(const void* p, int n)
{
    bool ok = true;
    __try {
        const volatile BYTE* q = (const volatile BYTE*)p;
        BYTE x = 0;
        for (int i = 0; i < n; i += 32) x ^= q[i];
        x ^= q[n - 1];
        (void)x;
    } __except (EXCEPTION_EXECUTE_HANDLER) { ok = false; }
    return ok;
}

// ------------------------------------------------------------------ which script functions we care about
enum { K_NONE = 0, K_OPEN_A, K_OPEN_W, K_POST, K_COUNT };
static const char* K_NAME[K_COUNT] = { "", "OpenAbilityMenu", "OpenWeaponMenu", "PostRender" };

#define HT_SIZE 16384
struct FnSlot { void* volatile fn; volatile int cls; };
static FnSlot g_ht[HT_SIZE];
static volatile LONG g_htUsed = 0;

static int ClassifyName(void* fn)
{
    char nm[128];
    NameOfObj(fn, nm, sizeof(nm));
    for (int k = 1; k < K_COUNT; k++) if (strcmp(nm, K_NAME[k]) == 0) return k;
    return 0;
}
static int Classify(void* fn)
{
    unsigned h = ((((DWORD)(size_t)fn) >> 4) * 2654435761u) >> 18;     // 14 bits
    for (int n = 0; n < HT_SIZE; n++) {
        FnSlot* s = &g_ht[(h + n) & (HT_SIZE - 1)];
        void* f = s->fn;
        if (f == fn) return s->cls;
        if (!f) {
            if (g_htUsed > HT_SIZE - HT_SIZE / 4) return 0;     // table nearly full: stop learning new ones
            int c = ClassifyName(fn);
            s->cls = c;
            s->fn = fn;
            InterlockedIncrement(&g_htUsed);
            return c;
        }
    }
    return 0;
}

// "ConsoleCommand" and the HUD movie's "CallMethodVoid": recognised by name, cached by address
static void* g_ccKey[4096]; static char g_ccVal[4096];
static bool IsConsoleCommandFn(void* fn)
{
    unsigned h = ((unsigned)(size_t)fn >> 4) & 4095;
    if (g_ccKey[h] == fn) return g_ccVal[h] != 0;
    char nm[96]; NameOfObj(fn, nm, sizeof(nm));
    const char* b = strrchr(nm, '.'); b = b ? b + 1 : nm;
    bool r = !strcmp(b, "ConsoleCommand");
    g_ccKey[h] = fn; g_ccVal[h] = r ? 1 : 0;
    return r;
}
static void* g_cmvKey[1024]; static signed char g_cmvVal[1024];
static bool IsCmvFn(void* fn)
{
    unsigned h = ((unsigned)(size_t)fn >> 4) & 1023;
    if (g_cmvKey[h] == fn) return g_cmvVal[h] != 0;
    char nm[96]; NameOfObj(fn, nm, sizeof(nm));
    bool r = !strcmp(nm, "CallMethodVoid");
    g_cmvKey[h] = fn; g_cmvVal[h] = r ? 1 : 0;
    return r;
}

// the first script function called every game frame that is called "ModifyVelocity": a sign that the world is running (not paused / in a menu)
static void* g_ntSeen[4096];
static void TickLearn(void* fn)
{
    unsigned h = (((DWORD)(size_t)fn) >> 4) * 2654435761u >> 20;
    for (int n = 0; n < 4096; n++) {
        void** sl = &g_ntSeen[(h + n) & 4095];
        if (*sl == fn) return;
        if (!*sl) {
            *sl = fn;
            char nm[96]; NameOfObj(fn, nm, sizeof(nm));
            if (!strcmp(nm, "ModifyVelocity")) { g_tickFn = fn; Log("learned the world update function (%p)", fn); }
            return;
        }
    }
}

// the game calls FlashMovie.CallMethodVoid on the HUD movie all the time: learn both
static void MovieCmvSeen(void* self, void* fn)
{
    if (self != g_movHud) {
        char nm[64]; NameOfObj(self, nm, sizeof(nm));
        if (strcmp(nm, "HUD") != 0) return;
        if (!g_movHud) Log("learned the HUD Flash movie %p and CallMethodVoid %p", self, fn);
        g_movHud = self;
    }
    g_movCMV = fn;
}

// ------------------------------------------------------------------ calling into the game
static void RawPE(void* obj, void* fnPtr, void* parmPtr)
{
    DWORD trAddr = g_trPE;
    __asm {
        push 0
        push parmPtr
        push fnPtr
        mov  ecx, obj
        call trAddr
    }
}

static int RawCBN(void* thisPtr, const WCHAR* cmdText, void* outDev, void* executor)
{
    DWORD trAddr = g_trCBN; int r = 0;
    __asm {
        push executor
        push outDev
        push cmdText
        mov  ecx, thisPtr
        call trAddr
        mov  r, eax
    }
    return r;
}

// run one console command on the PlayerController through the game's own command path
static bool RunCmd(const WCHAR* text, int* retv)
{
    if (retv) *retv = 0;
    if (g_dead || !g_pc || !g_cbnReady || !g_trCBN) return false;
    bool okk = true; int r = 0;
    g_injecting = 1;
    __try { r = RawCBN(g_pc, text, g_cbnAr, g_cbnExec); }
    __except (EXCEPTION_EXECUTE_HANDLER) { g_dead = 1; okk = false; }
    g_injecting = 0;
    if (!okk) LogAlways("!! exception inside a command - the mod is now OFF for this session");
    if (retv) *retv = r;
    return okk;
}

// run a console line the way the game's own script does (its ConsoleCommand function, seen being called); understands "set Class.Property Value"
static bool RunConsole(const WCHAR* text)
{
    if (g_dead || !g_ccSelf || !g_ccFnP) return false;
    if (!Readable(g_ccSelf, 0x30) || !Readable(g_ccFnP, 0x30)) return false;
    if (NowMs() - g_ccAt > 120000.0) {                                 // learned a while ago: check the objects are still what they were
        char a[64], b[64]; NameOfObj(g_ccSelf, a, sizeof(a)); NameOfObj(g_ccFnP, b, sizeof(b));
        if (strncmp(a, "Shock", 5) != 0 || strcmp(b, "ConsoleCommand") != 0) return false;
    }
    static WCHAR buf[200];
    int n = 0; while (text[n] && n < 190) { buf[n] = text[n]; n++; } buf[n] = 0;
    DWORD parms[16]; memset(parms, 0, sizeof(parms));
    parms[0] = (DWORD)(size_t)buf; parms[1] = (DWORD)(n + 1); parms[2] = (DWORD)(n + 1);
    bool okk = true;
    g_injecting = 1;
    __try { RawPE(g_ccSelf, g_ccFnP, parms); }
    __except (EXCEPTION_EXECUTE_HANDLER) { okk = false; }
    g_injecting = 0;
    if (!okk) Log("exception inside ConsoleCommand - not repeated");
    return okk;
}

// call a method of the HUD Flash movie by name (no arguments)
static bool CallHud(const WCHAR* m)
{
    if (g_dead || !g_movHud || !g_movCMV || !Readable(g_movHud, 0x30) || !Readable(g_movCMV, 0xb0)) return false;
    static WCHAR buf[64];
    int n = 0; while (m[n] && n < 62) { buf[n] = m[n]; n++; } buf[n] = 0;
    DWORD parms[8]; memset(parms, 0, sizeof(parms));
    parms[0] = (DWORD)(size_t)buf; parms[1] = (DWORD)(n + 1); parms[2] = (DWORD)(n + 1);
    bool okk = true;
    g_injecting = 1;
    __try { RawPE(g_movHud, g_movCMV, parms); }
    __except (EXCEPTION_EXECUTE_HANDLER) { okk = false; }
    g_injecting = 0;
    if (!okk) Log("exception inside the HUD movie call %ls", m);
    return okk;
}

// ------------------------------------------------------------------ the virtual right stick
static float MapStick(float v)
{
    float u = (v < 0.0f) ? -v : v, sg = (v < 0.0f) ? -1.0f : 1.0f;
    float root = -STICK_ICPT / STICK_SLOPE;
    if (u <= root) return 0.0f;
    return sg * (STICK_SLOPE * u + STICK_ICPT);
}
static void WriteSticksDirect(float vx, float vy)
{
    if (!g_pc) return;
    float wx = MapStick(vx), wy = MapStick(vy);
    __try {
        for (int k = 0; k < 2; k++) *(volatile float*)((BYTE*)g_pc + OFF_X[k]) = wx;
        for (int k = 0; k < 2; k++) *(volatile float*)((BYTE*)g_pc + OFF_Y[k]) = wy;
    } __except (EXCEPTION_EXECUTE_HANDLER) { g_dead = 1; LogAlways("!! exception while writing the stick values - the mod is now OFF for this session"); }
}
static void CentreSticks()
{
    g_ovActive = 0; g_ovX = 0.0f; g_ovY = 0.0f;
    if (g_directSteer) { WriteSticksDirect(0.0f, 0.0f); g_directSteer = 0; }
}
// what the game does every frame while a controller is connected: the four stick commands, then RightStickChanging and LeftStickChanging
static void RunFullStickFrame(float vx, float vy)
{
    int r = 0;
    RunCmd(L"UpdateRadialMenu_LX Speed=0.000000", &r);
    RunCmd(L"UpdateRadialMenu_LY Speed=0.000000", &r);
    WCHAR w[96];
    _snwprintf(w, 95, L"UpdateRadialMenu_RX Speed=%f", (double)vx); w[95] = 0; RunCmd(w, &r);
    _snwprintf(w, 95, L"UpdateRadialMenu_RY Speed=%f", (double)vy); w[95] = 0; RunCmd(w, &r);
    RunCmd(L"RightStickChanging", &r);
    RunCmd(L"LeftStickChanging", &r);
}

// ------------------------------------------------------------------ settings
static int ParseKey(const char* s)
{
    while (*s == ' ' || *s == '\t') s++;
    if (!*s) return 0;
    if (!_strnicmp(s, "NUMPAD", 6) && s[6] >= '0' && s[6] <= '9' && !s[7]) return VK_NUMPAD0 + (s[6] - '0');
    if (!_strnicmp(s, "MOUSE", 5)) {
        switch (atoi(s + 5)) { case 1: return VK_LBUTTON; case 2: return VK_RBUTTON; case 3: return VK_MBUTTON; case 4: return VK_XBUTTON1; case 5: return VK_XBUTTON2; }
        return 0;
    }
    if (!_stricmp(s, "COMMA")) return VK_OEM_COMMA;
    if (!_stricmp(s, "PERIOD")) return VK_OEM_PERIOD;
    if (!_stricmp(s, "TAB")) return VK_TAB;
    if (!_stricmp(s, "SPACE")) return VK_SPACE;
    if (!_stricmp(s, "SHIFT")) return VK_SHIFT;
    if (!_stricmp(s, "CTRL")) return VK_CONTROL;
    if (!_stricmp(s, "ALT")) return VK_MENU;
    if (!_stricmp(s, "CAPSLOCK")) return VK_CAPITAL;
    if (!_stricmp(s, "LSHIFT")) return VK_LSHIFT;
    if (!_stricmp(s, "LCTRL")) return VK_LCONTROL;
    if (!_stricmp(s, "LALT")) return VK_LMENU;
    if (!_stricmp(s, "GRAVE")) return VK_OEM_3;
    if ((s[0] == 'F' || s[0] == 'f') && s[1] >= '0' && s[1] <= '9') { int n = atoi(s + 1); if (n >= 1 && n <= 12) return VK_F1 + n - 1; }
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) return (int)strtol(s, NULL, 16);
    if (s[1] == 0) { char c = s[0]; if (c >= 'a' && c <= 'z') c -= 32; return (unsigned char)c; }
    return 0;
}

// a key setting: empty or unrecognised -> the default, NONE -> 0 (off)
static int IniKey(const char* section, const char* name, const char* defText)
{
    char b[64];
    GetPrivateProfileStringA(section, name, defText, b, sizeof(b), g_ini);
    char* sc = strchr(b, ';'); if (sc) *sc = 0;                       // allow a trailing comment
    int L = (int)strlen(b); while (L > 0 && (b[L - 1] == ' ' || b[L - 1] == '\t' || b[L - 1] == '\r')) b[--L] = 0;
    const char* s = b; while (*s == ' ' || *s == '\t') s++;
    if (!*s) return ParseKey(defText);
    if (!_stricmp(s, "NONE")) return 0;
    int k = ParseKey(s);
    return k ? k : ParseKey(defText);
}
static float IniFloat(const char* section, const char* name, const char* def)
{
    char b[48];
    GetPrivateProfileStringA(section, name, def, b, sizeof(b), g_ini);
    char* sc = strchr(b, ';'); if (sc) *sc = 0;
    return (float)atof(b);
}

static void LoadConfig(bool first)
{
    if (first) g_logOn = GetPrivateProfileIntA("Debug", "Log", 0, g_ini) != 0;
    g_keyA = IniKey("Wheel", "PlasmidWheelKey", "TAB");
    g_keyW = IniKey("Wheel", "WeaponWheelKey", "E");
    g_steerDelay = GetPrivateProfileIntA("Wheel", "SteerDelayMs", 0, g_ini);
    g_holdDelay  = GetPrivateProfileIntA("Wheel", "HoldDelayMs", 0, g_ini);
    g_invertY    = GetPrivateProfileIntA("Wheel", "InvertY", 0, g_ini);
    g_sens  = IniFloat("Wheel", "Sensitivity", "0.005");
    g_mDead = IniFloat("Wheel", "Deadzone", "0.25");
    g_ptrR  = IniFloat("Advanced", "PointerRadius", "1.25");
    g_bkDeg = IniFloat("Advanced", "Backlash", "4");
    g_mfKey = IniKey("Keys", "MouseFixKey", "NONE");
    g_ibKey = IniKey("Keys", "InjectBioAmmoKey", "NONE");
    g_preReset = GetPrivateProfileIntA("Advanced", "PreResetPlasmid", 1, g_ini);
    g_kaMs     = GetPrivateProfileIntA("Advanced", "KeepAliveMs", 1000, g_ini);
    g_prOn = GetPrivateProfileIntA("Prompts", "KeyPrompts", 1, g_ini);
    g_prX = (int)GetPrivateProfileIntA("Advanced", "IconX", 0, g_ini);
    g_prY = (int)GetPrivateProfileIntA("Advanced", "IconY", 0, g_ini);
    if (g_prX < -99) g_prX = -99; if (g_prX > 99) g_prX = 99;
    if (g_prY < -99) g_prY = -99; if (g_prY > 99) g_prY = 99;
    if (g_kaMs != 0 && g_kaMs < 200) g_kaMs = 200;
    if (g_kaMs > 5000) g_kaMs = 5000;
    if (g_sens < 0.0001f) g_sens = 0.0001f; if (g_sens > 0.1f) g_sens = 0.1f;
    if (g_mDead < 0.0f) g_mDead = 0.0f; if (g_mDead > 0.95f) g_mDead = 0.95f;
    if (g_ptrR < 0.5f) g_ptrR = 0.5f; if (g_ptrR > 4.0f) g_ptrR = 4.0f;
    if (g_bkDeg < 0.0f) g_bkDeg = 0.0f; if (g_bkDeg > 30.0f) g_bkDeg = 30.0f;
    if (g_steerDelay < 0) g_steerDelay = 0; if (g_steerDelay > 5000) g_steerDelay = 5000;
    if (g_holdDelay < 0) g_holdDelay = 0; if (g_holdDelay > 1000) g_holdDelay = 1000;
    if (first) Log("settings: plasmid key 0x%02x, weapon key 0x%02x, mouse fix key 0x%02x, inject key 0x%02x, steerDelay %d ms, holdDelay %d ms, sensitivity %.4f, deadzone %.2f, preReset %d, keepAlive %d ms",
                   g_keyA, g_keyW, g_mfKey, g_ibKey, g_steerDelay, g_holdDelay, g_sens, g_mDead, g_preReset, g_kaMs);
}

// ------------------------------------------------------------------ the game's viewport: its key binds and its list of playing movies
static u32 U(const void* p) { return (u32)(size_t)p; }
static u32 At(u32 obj, u32 off)
{
    if (!obj) return 0;
    __try { return *(const volatile u32*)(obj + off); }
    __except (EXCEPTION_EXECUTE_HANDLER) { return 0; }
}
static u32 Viewport()  { u32 c = At(At(A_ENGINE, 0), 0x44); return (c && At(c, 0x40)) ? At(At(c, 0x3C), 0) : 0; }     // the first viewport
static u32 InputObj()  { return At(Viewport(), 0x7C); }
static u32 GuiObj()    { return At(Viewport(), 0x74); }
static int ActiveContext(char* out, int n) { u32 i = InputObj(); strcpy(out, "?"); return i ? NameFromIndex(At(i, 0x7A0), At(i, 0x7A4), out, n) : 0; }
static u32 MovieCount(u32* data)
{
    u32 g = GuiObj(), n = At(g, 0x178);
    *data = At(g, 0x174);
    return (*data && n > 0 && n <= 64) ? n : 0;
}
static int TopMovie(char* out, int n)                     // 0 = unknown
{
    u32 d, c = MovieCount(&d);
    out[0] = 0;
    return c ? NameOfObj((void*)(size_t)At(d, (c - 1) * 4), out, n) : 0;
}
static u32 HudMovie()
{
    u32 d, c = MovieCount(&d);
    for (u32 i = 0; i < c; i++) { char nm[96]; u32 m = At(d, i * 4); if (NameOfObj((void*)(size_t)m, nm, sizeof(nm)) && !strcmp(nm, "HUD")) return m; }
    return 0;
}
static void MovieStack(char* out, int n)
{
    u32 d, c = MovieCount(&d);
    out[0] = 0;
    if (!c) { _snprintf(out, n - 1, "(not readable)"); out[n - 1] = 0; return; }
    for (u32 i = 0; i < c; i++) {
        char nm[96]; NameOfObj((void*)(size_t)At(d, i * 4), nm, sizeof(nm));
        if (strlen(out) + strlen(nm) + 4 < (size_t)n) { if (i) strcat(out, " > "); strcat(out, nm); }
    }
}

// ------------------------------------------------------------------ PC prompts, part 1 (game thread): which key does what
static bool IsPadIndex(int k) { return (k >= 0x98 && k <= 0x9F) || (k >= 0xA4 && k <= 0xB7); }     // the game's own controller entries

// the key bound to a command in the set of binds that is active right now (a wheel is open, so: what really works in the wheel). 0 = none
static int KeyFor(const char* cmd)
{
    u32 ctx = At(InputObj(), 0x7A8); if (!ctx) return 0;
    int found = 0;
    __try {
        for (int k = 1; k < 255 && !found; k++) {
            if (IsPadIndex(k)) continue;
            const u32* s = (const u32*)(ctx + 0x38 + (u32)k * 12);
            const WCHAR* w = (const WCHAR*)(size_t)s[0];
            if (!w || s[1] < 2 || s[1] > 2048) continue;
            // a bind can hold several commands: "A | B | onRelease C"
            while (*w && !found) {
                while (*w == ' ' || *w == '|') w++;
                int i = 0;
                while (cmd[i] && ((w[i] | 32) == (WCHAR)(cmd[i] | 32))) i++;
                if (!cmd[i] && (w[i] == 0 || w[i] == ' ' || w[i] == '|')) found = k;
                while (*w && *w != '|') w++;
            }
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) { found = 0; }
    return found;
}

// key code -> the game's own key picture. Codes are normal Windows key codes; the mouse wheel is 0xEC / 0xED and mouse 4-8 are 0xC1-0xC5 in this engine.
static void IconFor(int vk, char* out, int n)
{
    static const struct { int vk; const char* icon; } T[] = {
        { 0x01, "LeftMouse" }, { 0x02, "RightMouse" }, { 0x04, "MiddleMouse" }, 
        { 0xEC, "MouseWheelUp" }, { 0xED, "MouseWheelDown" },
        { 0x08, "Backspace" }, { 0x09, "Tab" }, { 0x0D, "Enter" }, { 0x10, "SHIFT" }, { 0xA0, "SHIFT" }, { 0xA1, "SHIFT" },
        { 0x11, "CTRL" }, { 0xA2, "CTRL" }, { 0xA3, "CTRL" }, { 0x12, "ALT" }, { 0xA4, "ALT" }, { 0xA5, "ALT" },
        { 0x14, "CapsLock" }, { 0x1B, "Escape" }, { 0x20, "SPACE" }, { 0x21, "PageUp" }, { 0x22, "PageDown" }, { 0x23, "End" }, { 0x24, "Home" },
        { 0x25, "Left" }, { 0x26, "Up" }, { 0x27, "Right" }, { 0x28, "Down" }, { 0x2D, "Insert" }, { 0x2E, "Delete" },
        { 0xBA, "Semicolon" }, { 0xBB, "Equals" }, { 0xBC, "Comma" }, { 0xBD, "Minus" }, { 0xBE, "Period" }, { 0xBF, "Slash" },
        { 0xC0, "Tilde" }, { 0xDB, "LeftBracket" }, { 0xDC, "Backslash" }, { 0xDD, "RightBracket" }, { 0xDE, "SingleQuote" }, { 0, 0 } };
    char nm[32]; nm[0] = 0;
    if ((vk >= 'A' && vk <= 'Z') || (vk >= '0' && vk <= '9')) { nm[0] = (char)vk; nm[1] = 0; }
    else if (vk >= 0x70 && vk <= 0x7B) _snprintf(nm, sizeof(nm), "F%d", vk - 0x6F);
    else for (int i = 0; T[i].icon; i++) if (T[i].vk == vk) { strcpy(nm, T[i].icon); break; }
    if (!nm[0]) {                                          // this game has no picture for the side mouse buttons and the number pad: plain text
        static const struct { int vk; const char* text; } X[] = { { 0x05, "MOUSE 4" }, { 0x06, "MOUSE 5" }, { 0xC1, "MOUSE 4" }, { 0xC2, "MOUSE 5" }, { 0xC3, "MOUSE 6" }, { 0xC4, "MOUSE 7" }, { 0xC5, "MOUSE 8" }, { 0x6A, "NUM *" }, { 0x6B, "NUM +" }, { 0x6D, "NUM -" },
            { 0x6E, "NUM ." }, { 0x6F, "NUM /" }, { 0x90, "NUM LOCK" }, { 0, 0 } };
        char tx[24]; _snprintf(tx, sizeof(tx), "0x%02X", vk);
        if (vk >= 0x60 && vk <= 0x69) _snprintf(tx, sizeof(tx), "NUM %d", vk - 0x60);
        for (int i = 0; X[i].text; i++) if (X[i].vk == vk) { strcpy(tx, X[i].text); break; }
        _snprintf(out, n - 1, "[%s]", tx); out[n - 1] = 0; return;
    }
    char pos[32]; pos[0] = 0;
    if (g_prX) _snprintf(pos, sizeof(pos), " x=%d", g_prX);
    if (g_prY) _snprintf(pos + strlen(pos), sizeof(pos) - strlen(pos), " y=%d", g_prY);
    pos[sizeof(pos) - 1] = 0;
    _snprintf(out, n - 1, "<img src=Key_%s%s>", nm, pos); out[n - 1] = 0;
}

static bool PadMode() { u32 o = At(GuiObj(), 0xC0); return o && (At(o, 0x7C) & 1); }      // the game's own controller option

static void BuildPrompts(bool restore)
{
    char ic[P_COUNT][64]; int mode[P_COUNT]; memset(ic, 0, sizeof(ic)); memset(mode, 0, sizeof(mode));
    bool pad = PadMode(); int kh = 0, ke = 0;
    if (g_prOn && !pad && !restore) {
        kh = KeyFor("ConsumeMedHypo");
        ke = g_ibKey ? g_ibKey : KeyFor("InjectBioAmmo");
        if (kh) IconFor(kh, ic[P_HEALTH], 64);
        if (ke) IconFor(ke, ic[P_EVE], 64);
        mode[P_HEALTH] = kh ? 1 : 2;                       // no key does this: the line would only confuse
        mode[P_EVE]    = ke ? 1 : 2;
        char pos[32]; pos[0] = 0;
        if (g_prX) _snprintf(pos, sizeof(pos), " x=%d", g_prX);
        if (g_prY) _snprintf(pos + strlen(pos), sizeof(pos) - strlen(pos), " y=%d", g_prY);
        pos[sizeof(pos) - 1] = 0;
        _snprintf(ic[P_ABILITY], 63, "<img src=MouseBase%s>", pos);
        strcpy(ic[P_WEAPON], ic[P_ABILITY]);
        mode[P_ABILITY] = mode[P_WEAPON] = 1;
    }
    EnterCriticalSection(&g_pcs);
    memcpy(g_prIcon, ic, sizeof(ic)); memcpy(g_prMode, mode, sizeof(mode));
    LeaveCriticalSection(&g_pcs);
    InterlockedExchange(&g_prHits, 0);
    g_prTouched = restore ? 0 : 1;
    if (restore) { Log("prompts: the game opened a wheel itself, its own prompts are back"); return; }
    Log("prompts: on %d, controller mode %d, first aid key 0x%02x %s, EVE key 0x%02x %s", g_prOn, pad ? 1 : 0, kh, ic[P_HEALTH], ke, ic[P_EVE]);
}

// Ask the game to run a HUD call named "WheelMousePrompts" the way it runs all its HUD calls. Our hook catches it when its turn comes, so the
// text is only touched where and when the game itself works on the HUD.
static const char PROMPT_CALL[] = "WheelMousePrompts";
static bool QueueHudCall(const char* method)
{
    if (g_prDead) return false;
    u32 hud = HudMovie(); if (!hud) return false;
    typedef void (__cdecl *Fn)(u32 movie, const char* method, const char* format, ...);
    __try { ((Fn)A_QUEUECALL)(hud, method, ""); }
    __except (EXCEPTION_EXECUTE_HANDLER) { g_prDead = 1; }
    if (g_prDead) LogAlways("!! exception while queueing a HUD call - the PC prompts are now off, the wheels still work");
    return !g_prDead;
}
static void QueuePrompts() { QueueHudCall(PROMPT_CALL); }

// ------------------------------------------------------------------ PC prompts, part 2 (inside the HUD call): change the text fields
// text in a Flash string object: short text is stored inside it, long text behind a pointer
static const char* FlashStr(u32 s) { return (*(const BYTE*)s == 0xFF) ? *(const char**)(s + 12) : (const char*)(s + 1); }

static int PromptIndex(u32 field)                         // which prompt this text field is, -1 = none of ours
{
    const char* var = FlashStr(*(u32*)(field + 0x84) + 0x20);
    for (int p = 0; p < P_COUNT; p++) if (!strcmp(var, P_VAR[p])) return p;
    return -1;
}
static void PromptText(u32 field, int p)
{
    const char* cur = FlashStr(field + 0xBC);
    if (cur[0] && cur[0] != '<' && cur[0] != '[' && strlen(cur) < sizeof(g_prText[0]) && strcmp(cur, g_prText[p])) strcpy(g_prText[p], cur);
    if (!g_prText[p][0]) return;                            // never seen the game's own text: leave it alone
    char want[300]; want[0] = 0;
    if (g_prMode[p] == 0) strcpy(want, g_prText[p]);
    else if (g_prMode[p] == 1) { _snprintf(want, sizeof(want) - 1, "%s %s", g_prIcon[p], g_prText[p]); want[sizeof(want) - 1] = 0; }
    InterlockedIncrement(&g_prHits);
    if (!strcmp(cur, want)) return;
    typedef void (__thiscall *Fn)(void*, const char*);
    ((Fn)A_SETTEXT)((void*)(size_t)field, want);            // the text field's own "set text"
}
// the i-th thing inside a sprite. Always read fresh: setting a text with a key icon adds the icon to this same list, which can move it in memory
static u32 Child(u32 sprite, int i)
{
    u32 list = *(u32*)(sprite + 0x8C); int n = *(int*)(sprite + 0x90);
    return (list && n <= 4096 && i < n) ? *(u32*)(list + (u32)i * 8 + 4) : 0;
}
static int ChildCount(u32 sprite) { int n = *(int*)(sprite + 0x90); return (n > 0 && n <= 4096) ? n : 0; }
#define ICON_DEPTH 300                                     // the game puts the pictures of a text at this depth and above
static void WalkSprite(u32 sprite, int depth, int* budget)
{
    u32 field[8]; int which[8]; int nf = 0;
    g_prStep = "looking for the prompts";
    for (int i = 0; i < ChildCount(sprite) && *budget > 0; i++) {
        u32 c = Child(sprite, i); if (!c) continue;
        (*budget)--;
        u32 vt = *(u32*)c;
        if (vt == A_VT_TEXT) { int p = PromptIndex(c); if (p >= 0 && nf < 8) { field[nf] = c; which[nf++] = p; } }
        else if (vt == A_VT_SPRITE && depth < 12) { WalkSprite(c, depth + 1, budget); g_prStep = "looking for the prompts"; }
    }
    if (!nf) return;
    g_prStep = "setting a prompt text";
    for (int i = 0; i < nf; i++) PromptText(field[i], which[i]);
    if (!g_prText[which[0]][0]) return;
    // besides the text and its own key icons, the only picture in a prompt is the controller button: show it only with the game's own prompt
    g_prStep = "showing or hiding the controller button";
    BYTE show = g_prMode[which[0]] == 0 ? 1 : 0;
    typedef void (__thiscall *Fn)(void*, int);
    for (int i = 0; i < ChildCount(sprite); i++) {
        u32 c = Child(sprite, i);
        if (!c || *(u32*)c != A_VT_SPRITE || *(int*)(c + 0x2C) >= ICON_DEPTH) continue;
        if (*(BYTE*)(c + 0x6E) != show) ((Fn)A_SETVISIBLE)((void*)(size_t)c, show);
    }
}
static u32 g_exCode = 0, g_exAt = 0, g_exData = 0;
static int NoteEx(EXCEPTION_POINTERS* e)
{
    g_exCode = e->ExceptionRecord->ExceptionCode; g_exAt = U(e->ExceptionRecord->ExceptionAddress);
    g_exData = e->ExceptionRecord->NumberParameters > 1 ? (u32)e->ExceptionRecord->ExceptionInformation[1] : 0;
    return EXCEPTION_EXECUTE_HANDLER;
}
static void ApplyPrompts(u32 movie)
{
    EnterCriticalSection(&g_pcs);
    __try {
        u32 root = *(u32*)(movie + 0x120);
        u32 sprite = root ? *(u32*)(root + 0x0C) : 0;
        int budget = 20000;
        if (sprite && *(u32*)sprite == A_VT_SPRITE) WalkSprite(sprite, 0, &budget);
    } __except (NoteEx(GetExceptionInformation())) { g_prDead = 1; }
    LeaveCriticalSection(&g_pcs);
    if (g_prDead) LogAlways("!! exception %08x at %08x (data %08x) while %s - the PC prompts are now off, the wheels still work", g_exCode, g_exAt, g_exData, g_prStep);
}

// every call the game makes to one of its movies comes through here. 1 = it was ours, do not pass it on
static int __cdecl C_Call(void* movie, const u32* name)
{
    int ours = 0; char nm[48]; nm[0] = 0;
    __try {
        const WCHAR* w = (const WCHAR*)(size_t)name[0];
        if (w && name[1] > 1) {
            int i = 0;
            while (i < 47 && w[i]) { nm[i] = (char)w[i]; i++; }
            nm[i] = 0;
            ours = !strcmp(nm, PROMPT_CALL);
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) { ours = 0; }
    if (ours) { if (!g_prDead) ApplyPrompts(U(movie)); return 1; }
    if (g_logOn) {
        static volatile LONG nLog = 0;
        if ((strstr(nm, "Quest") || strstr(nm, "RadialMenu") || !strcmp(nm, "OpenAbilityMenu") || !strcmp(nm, "OpenWeaponMenu"))
            && InterlockedIncrement(&nLog) <= 400) Log("  HUD call: %s", nm);
    }
    return 0;
}
// After pushad(32)+pushfd(4) the first argument is at [esp+40].
static __declspec(naked) void Hook_Call()
{
    __asm {
        pushad
        pushfd
        mov  eax, [esp + 40]     // name of the method
        push eax
        push ecx                 // the movie
        call C_Call
        add  esp, 8
        test eax, eax
        jnz  ours
        popfd
        popad
        jmp  dword ptr [g_trCall]
    ours:
        popfd
        popad
        ret  8
    }
}

// ------------------------------------------------------------------ mouse (a low-level hook on its own thread; the game re-centring the cursor is ignored)
static LRESULT CALLBACK MouseLL(int code, WPARAM w, LPARAM l)
{
    if (code == HC_ACTION && w == WM_MOUSEMOVE) {
        const MSLLHOOKSTRUCT* ms = (const MSLLHOOKSTRUCT*)l;
        POINT cur = ms->pt;
        GetCursorPos(&cur);                                 // inside the hook the cursor is still at its OLD position
        LONG ddx = ms->pt.x - cur.x, ddy = ms->pt.y - cur.y;
        bool injected = (ms->flags & LLMHF_INJECTED) != 0;
        bool toCentre = labs(ms->pt.x - g_cx) <= 2 && labs(ms->pt.y - g_cy) <= 2 && (labs(ddx) > 2 || labs(ddy) > 2);
        if (!injected && !toCentre) { InterlockedExchangeAdd(&g_mdx, ddx); InterlockedExchangeAdd(&g_mdy, ddy); }
    }
    return CallNextHookEx(NULL, code, w, l);
}
static DWORD WINAPI MouseThread(LPVOID)
{
    HHOOK hk = SetWindowsHookExA(WH_MOUSE_LL, MouseLL, g_self, 0);
    Log("mouse: low-level hook %s", hk ? "installed" : "FAILED");
    MSG msg;
    while (GetMessageA(&msg, NULL, 0, 0) > 0) { TranslateMessage(&msg); DispatchMessageA(&msg); }
    return 0;
}

static bool Down(int vk) { return vk && (GetAsyncKeyState(vk) & 0x8000) != 0; }
static bool GameIsForeground()
{
    DWORD pid = 0; GetWindowThreadProcessId(GetForegroundWindow(), &pid);
    return pid == GetCurrentProcessId();
}

// mouse movement -> pointer inside the wheel -> virtual right stick
static void Steer(LONG mdx, LONG mdy)
{
    g_mvx += (float)mdx * g_sens;
    g_mvy += (float)(g_invertY ? mdy : -mdy) * g_sens;
    float m = sqrtf(g_mvx * g_mvx + g_mvy * g_mvy);
    if (m > g_ptrR) { g_mvx *= g_ptrR / m; g_mvy *= g_ptrR / m; m = g_ptrR; }
    float vx = 0.0f, vy = 0.0f;
    if (m >= g_mDead && m > 0.0f) {
        float ang = atan2f(g_mvy, g_mvx);
        if (g_bkDeg > 0.0f) {              // backlash: the chosen direction only follows the pointer once it is more than g_bkDeg away from it
            const float PI_ = 3.14159265f, h = g_bkDeg * PI_ / 180.0f;
            if (!g_bkHave) { g_bkAng = ang; g_bkHave = 1; }
            else {
                float d = ang - g_bkAng;
                while (d > PI_) d -= 2.0f * PI_;
                while (d < -PI_) d += 2.0f * PI_;
                if (d > h) g_bkAng = ang - h; else if (d < -h) g_bkAng = ang + h;
            }
            ang = g_bkAng;
        }
        vx = cosf(ang) * g_defl; vy = sinf(ang) * g_defl;
    } else g_bkHave = 0;
    double nw = NowMs();
    if (g_cbnFromStick && nw - g_lastStickCmd < 300.0) {     // a real controller is connected: the game sends stick commands, we rewrite them (see the command hook)
        g_ovX = vx; g_ovY = vy; g_ovActive = 1; g_directSteer = 0;
    } else {                                                 // no controller: write the stick values into the controller object, then run the game's stick commands
        g_ovActive = 0; g_directSteer = 1;
        WriteSticksDirect(vx, vy);
        if (g_cbnReady && g_pc && !g_dead) RunFullStickFrame(vx, vy);
    }
}

// After a load, the movie "LevelFadeIn" (the fade from black, about 2.5 seconds) lies on top of the HUD, and the game's own open / close commands
// do nothing unless the HUD is on top. The fade takes no input, so then the HUD is called directly.
static bool FadeSeen()  { char top[96]; return TopMovie(top, sizeof(top)) && !_stricmp(top, "LevelFadeIn"); }
static bool FadeOnTop() { return !g_prDead && FadeSeen(); }

// once per loaded save: the next press of the key does the mouse fix. The HUD object can keep its address over a load, so the fade counts as a load too
static void ArmMouseFix() { if (g_mfKey) { g_mfArmed = 1; g_mfArmAt = NowMs() + 1000.0; } }

// ------------------------------------------------------------------ the tick (game thread, once per frame)
static void Tick()
{
    double now = NowMs();
    if (now - g_lastTick < 2.0) return;          // at most once per ~2 ms
    g_lastTick = now;
    if (g_dead) return;

    bool fg = GameIsForeground();

    // mouse fix: the first press of the key after a save loads, once per load
    { static bool was = false; bool f = FadeSeen(); if (f && !was) ArmMouseFix(); was = f; }
    if (g_mfKey && g_mfArmed && now >= g_mfArmAt && g_state == 0 && fg && Down(g_mfKey)) {
        bool a = RunConsole(L"set Engine.PlayerInput MouseAccelThreshold 0.0");
        bool b = a && RunConsole(L"set Engine.PlayerInput MouseSmoothingMode 0");
        Log("mouse fix: accel %s, smoothing %s%s", a ? "ok" : "NOT RUN", b ? "ok" : "NOT RUN", a ? "" : " (no ConsoleCommand call seen from the game yet, will try again on the next press)");
        if (a) g_mfArmed = 0;
    }

    // InjectBioAmmo: one press = one command. Only while the world is running (not paused, no menu) or while one of our wheels is open.
    {
        LONG tn = g_tickN; if (tn != g_ibLastN) { g_ibLastN = tn; g_ibRunAt = now; }
        bool kd = g_ibKey && fg && Down(g_ibKey);
        if (kd && !g_ibWas && g_cbnReady && g_pc) {
            bool running = (g_tickFn && (now - g_ibRunAt < 300.0)) || g_state != 0;
            if (running) { int r = 0; RunCmd(L"InjectBioAmmo", &r); Log("inject: key pressed, ran InjectBioAmmo -> %d", r); }
            else Log("inject: key pressed but the world is not running, ignored");
        }
        g_ibWas = kd;
    }

    LONG mdx = InterlockedExchange(&g_mdx, 0), mdy = InterlockedExchange(&g_mdy, 0);     // always drain the mouse

    bool ka = fg && Down(g_keyA), kw = fg && Down(g_keyW);
    bool edgeA = ka && !g_wasA, edgeW = kw && !g_wasW;
    g_wasA = ka; g_wasW = kw;
    if (fg) {
        HWND fw = GetForegroundWindow(); RECT rc;
        if (fw && GetWindowRect(fw, &rc)) { g_cx = (rc.left + rc.right) / 2; g_cy = (rc.top + rc.bottom) / 2; }
    }

    if (g_logOn) {                                       // log every change of the movie list and the input context
        static char last[400] = ""; char ms[256], cx[96], both[400];
        MovieStack(ms, sizeof(ms)); ActiveContext(cx, sizeof(cx));
        _snprintf(both, sizeof(both) - 1, "movies: %s, input context: %s", ms, cx); both[sizeof(both) - 1] = 0;
        if (strcmp(both, last)) { strcpy(last, both); Log("%s", both); }
    }

    if (g_state == 0) {
        int want = 0;
        if (g_pend) {                                    // HoldDelayMs: waiting for the key to have been held long enough
            bool held = (g_pend == 1) ? ka : kw;
            if (!held) { g_pend = 0; return; }
            if (now < g_pendAt) return;
            want = g_pend; g_pend = 0;
        } else {
            want = edgeW ? 2 : (edgeA ? 1 : 0);
            if (!want) return;
            if (g_holdDelay > 0) { g_pend = want; g_pendAt = now + (double)g_holdDelay; return; }
        }
        LoadConfig(false);                               // the ini is re-read every time a wheel opens
        if (!g_cbnReady || !g_pc) { Log("cannot open the wheel yet: the game has not sent a command on the PlayerController (do anything once in the game)"); return; }
        g_mvx = 0.0f; g_mvy = 0.0f; g_bkHave = 0; g_ovActive = 0;
        int prevWheel = g_lastWheel;
        if (g_preReset && want == 1 && prevWheel == 1 && g_movHud && g_movCMV) {      // plasmid wheel again: start from the movie's own clean state
            bool okr = CallHud(L"ResetAbilityMenu");
            Log("pre-reset before reopening the plasmid wheel: %s", okr ? "ok" : "FAILED");
        }
        bool fade = FadeOnTop();
        if (fade) Log("  the load fade is on top of the HUD: calling the HUD directly");
        bool opened = fade ? QueueHudCall(want == 1 ? "OpenAbilityMenu" : "OpenWeaponMenu") : RunCmd(want == 1 ? L"OpenAbilityMenu" : L"OpenWeaponMenu", 0);
        if (opened) {
            g_state = want; g_tOpen = now; g_lastWheel = want; g_prBuilt = 0; g_prNext = 0.0;
            Log("opened the %s wheel", want == 1 ? "plasmid" : "weapon");
        }
        return;
    }

    // a wheel is open because of us
    bool still = (g_state == 1) ? ka : kw;
    double t = now - g_tOpen;

    if (g_kaMs > 0 && (g_kaLast < g_tOpen || now - g_kaLast >= (double)g_kaMs)) {     // first call right after the opening, then every KeepAliveMs
        g_kaLast = now;
        CallHud((g_state == 1) ? L"ShowPCWeaponSelector" : L"ShowPCAbilitySelector");      // the OTHER wheel's top bar (the same bar would make the wheel flash)
    }

    if (still) {
        if (!g_prDead && now >= g_prNext) {               // repeat for a while: some of it only exists once the wheel is drawn
            char ctx[96]; bool open = !ActiveContext(ctx, sizeof(ctx)) || !_strnicmp(ctx, "RadialActive", 12);
            if (open && !g_prBuilt) { g_prBuilt = 1; Log("  the game opened it after %.0f ms", t); BuildPrompts(false); }
            if (g_prBuilt) QueuePrompts();
            g_prNext = now + (t < 1500.0 ? 30.0 : 500.0);
        }
        if (t > g_steerDelay) Steer(mdx, mdy);
        return;
    }

    // key released: close (closing selects the highlighted slice), then centre the stick
    if (FadeOnTop()) { Log("  closing through the HUD directly"); QueueHudCall(g_state == 1 ? "LBReleased" : "RBReleased"); }
    else RunCmd((g_state == 1) ? L"CloseAbilityMenu" : L"CloseWeaponMenu", 0);
    CentreSticks();
    Log("closed the %s wheel after %.0f ms (prompt fields %ld)", g_state == 1 ? "plasmid" : "weapon", t, g_prHits);
    g_state = 0;
}

static void OnFrame(void* self)
{
    if (self != g_hud) {
        DWORD name = At(U(self), NAME_OFFSET);                  // the address alone is not enough: after a load the new HUD can get the address of an old object
        if (self == g_notHud && name == g_notHudName) return;
        char nm[96]; NameOfObj(self, nm, sizeof(nm));
        if (strncmp(nm, "ShockHUD", 8) != 0) { g_notHud = self; g_notHudName = name; return; }
        g_hud = self;
        Log("learned the HUD object %p", self);
        ArmMouseFix();
    }
    if (g_inTick) return;
    g_inTick = 1;
    Tick();
    g_inTick = 0;
}

// ------------------------------------------------------------------ hooks
static void __cdecl C_PE(void* self, void* fn, void* parms)
{
    if (g_dead) return;
    if (g_tickFn) { if (fn == g_tickFn) InterlockedIncrement(&g_tickN); } else TickLearn(fn);
    if (g_mfKey && parms && !g_injecting && IsConsoleCommandFn(fn)) { g_ccSelf = self; g_ccFnP = fn; g_ccAt = NowMs(); }
    if (g_injecting) return;
    int c = Classify(fn);
    if (!c) return;
    if (c == K_POST) { OnFrame(self); return; }
    if (c == K_OPEN_A) g_lastWheel = 1; else if (c == K_OPEN_W) g_lastWheel = 2;     // a wheel the game itself opened (a real controller)
    if (g_prTouched && g_state == 0) { BuildPrompts(true); QueuePrompts(); }          // give it the game's own prompts back
}

// After pushad(32)+pushfd(4) the first argument is at [esp+40].
static __declspec(naked) void Hook_PE()
{
    __asm {
        pushad
        pushfd
        mov  eax, [esp + 40]     // UFunction*
        mov  edx, [esp + 44]     // parameter block
        push edx
        push eax
        push ecx                 // this
        call C_PE
        add  esp, 12
        popfd
        popad
        jmp  dword ptr [g_trPE]
    }
}

static const WCHAR* __cdecl C_CBN(void* self, const WCHAR* cmdText, void* outDev, void* executor)
{
    if (g_dead || g_injecting) return 0;
    bool hit = false, isX = false, isY = false;
    __try {
        hit = (wcsncmp(cmdText, L"UpdateRadialMenu_R", 18) == 0);
        if (hit) { isX = (cmdText[18] == L'X'); isY = (cmdText[18] == L'Y'); }
    } __except (EXCEPTION_EXECUTE_HANDLER) { hit = false; }
    static void* s_notPc = 0;
    if (!hit && (!g_cbnReady || self != g_pc) && self != s_notPc && outDev && executor) {      // any command sent to the PlayerController shows us the command path
        char nm[96]; NameOfObj(self, nm, sizeof(nm));
        if (strncmp(nm, "ShockPlayerController", 21) == 0) {
            g_cbnAr = outDev; g_cbnExec = executor; g_pc = self; g_cbnReady = 1; g_cbnFromStick = 0;
            Log("learned the command path from a game command: this=%p", self);
        } else s_notPc = self;
    }
    if (hit && (isX || isY)) g_lastStickCmd = NowMs();
    if (!hit) return 0;

    if (!g_cbnReady || !g_cbnFromStick) {       // learn (or replace with the proven kind) the command path from the game's own stick command
        char nm[96]; NameOfObj(self, nm, sizeof(nm));
        if (strncmp(nm, "ShockPlayerController", 21) != 0) return 0;
        g_cbnAr = outDev; g_cbnExec = executor; g_pc = self;
        g_cbnReady = 1; g_cbnFromStick = 1;
        Log("learned the command path from a stick command: this=%p", self);
        return 0;
    }
    if (g_ovActive && (isX || isY) && self == g_pc) {           // a real controller is connected: put our value straight into the stick variables, just before the script runs
        float wx = MapStick(g_ovX), wy = MapStick(g_ovY);
        __try {
            for (int k = 0; k < 2; k++) *(volatile float*)((BYTE*)self + OFF_X[k]) = wx;
            for (int k = 0; k < 2; k++) *(volatile float*)((BYTE*)self + OFF_Y[k]) = wy;
        } __except (EXCEPTION_EXECUTE_HANDLER) { g_dead = 1; }
    }
    return 0;
}

// thiscall(this in ecx; stack: text, outputDevice, executor). After pushad+pushfd: text at [esp+40], device [esp+44], executor [esp+48].
static __declspec(naked) void Hook_CBN()
{
    __asm {
        pushad
        pushfd
        mov  eax, [esp + 48]
        mov  edx, [esp + 44]
        mov  ebx, [esp + 40]
        push eax
        push edx
        push ebx
        push ecx
        call C_CBN
        add  esp, 16
        test eax, eax
        jz   noswap
        mov  [esp + 40], eax
    noswap:
        popfd
        popad
        jmp  dword ptr [g_trCBN]
    }
}

static void __cdecl C_CF(void* self, void* frame, void* fn)
{
    (void)frame;
    if (g_dead || !fn) return;
    if (IsCmvFn(fn)) MovieCmvSeen(self, fn);
}

// thiscall(this = ecx, FFrame* (first stack argument), result, UFunction* (third))
static __declspec(naked) void Hook_CF()
{
    __asm {
        pushad
        pushfd
        mov  eax, [esp + 48]     // UFunction* (third argument)
        mov  edx, [esp + 40]     // FFrame*   (first argument)
        push eax
        push edx
        push ecx                 // this
        call C_CF
        add  esp, 12
        popfd
        popad
        jmp  dword ptr [g_trCF]
    }
}

static bool InstallAt(DWORD addr, int len, DWORD hookFn, DWORD* trOut)
{
    BYTE* tr = (BYTE*)VirtualAlloc(NULL, 64, MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READWRITE);
    if (!tr) return false;
    memcpy(tr, (const void*)addr, len);
    tr[len] = 0xE9;
    *(DWORD*)(tr + len + 1) = (addr + len) - (DWORD)(size_t)(tr + len + 5);
    *trOut = (DWORD)(size_t)tr;                  // set before patching so the hook can never see 0

    DWORD old = 0;
    if (!VirtualProtect((void*)addr, 16, PAGE_EXECUTE_READWRITE, &old)) return false;
    BYTE* p = (BYTE*)addr;
    for (int i = 5; i < len; i++) p[i] = 0x90;
    *(DWORD*)(p + 1) = hookFn - (addr + 5);
    p[0] = 0xE9;
    VirtualProtect((void*)addr, 16, old, &old);
    FlushInstructionCache(GetCurrentProcess(), (void*)addr, 16);
    return true;
}

static bool SameBytes(DWORD addr, const BYTE* sig, int n)
{
    __try { return memcmp((const void*)addr, sig, n) == 0; }
    __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}
static bool AllBytesMatch()
{
    return SameBytes(A_PROCESSEVENT, PRO_PE, (int)sizeof(PRO_PE)) && SameBytes(A_CBN, PRO_CBN, (int)sizeof(PRO_CBN)) && SameBytes(A_CALLFUNC, PRO_CF, (int)sizeof(PRO_CF));
}

static void SetupPrompts()
{
    bool ok = SameBytes(A_QUEUECALL, PRO_QC, (int)sizeof(PRO_QC)) && SameBytes(A_RUNCALL, PRO_RC, (int)sizeof(PRO_RC)) && SameBytes(A_GETTEXTNAME, PRO_GTN, (int)sizeof(PRO_GTN))
           && SameBytes(A_SETTEXT, PRO_ST, (int)sizeof(PRO_ST)) && SameBytes(A_SETVISIBLE, PRO_SV, (int)sizeof(PRO_SV))
           && At(A_VT_TEXT, 0x11C) == A_GETTEXTNAME && At(A_VT_TEXT, 0x120) == A_SETTEXT && At(A_VT_SPRITE, 0x68) == A_SETVISIBLE;
    if (!ok) { LogAlways("WheelMouse %s: the PC prompts are off, this part of the game was not recognised. The wheels still work.", WHEELMOUSE_VERSION); return; }
    if (InstallAt(A_RUNCALL, 8, (DWORD)(size_t)Hook_Call, &g_trCall)) InterlockedExchange(&g_prDead, 0);
    Log("prompts: hook %s", g_prDead ? "FAILED" : "ok");
}

static DWORD WINAPI Worker(LPVOID)
{
    LoadConfig(true);
    Log("==== WheelMouse %s started (pid %lu)", WHEELMOUSE_VERSION, GetCurrentProcessId());

    if ((DWORD)(size_t)GetModuleHandleA(NULL) != IMG_BASE) {
        LogAlways("WheelMouse %s: the game exe is not at 0x%08x - this is not the expected Steam build. The mod does nothing.", WHEELMOUSE_VERSION, IMG_BASE);
        return 0;
    }
    DWORD t0 = GetTickCount(); bool ok = false;
    for (;;) {                                           // the Steam wrapper decrypts the code a little after start-up
        if (AllBytesMatch()) { ok = true; break; }
        if (GetTickCount() - t0 > 180000) break;
        Sleep(250);
    }
    if (!ok) {
        LogAlways("WheelMouse %s: the game code does not match the expected build (ProcessEvent %s, command function %s, CallFunction %s). The mod does nothing.", WHEELMOUSE_VERSION,
                  SameBytes(A_PROCESSEVENT, PRO_PE, (int)sizeof(PRO_PE)) ? "ok" : "DIFFERENT", SameBytes(A_CBN, PRO_CBN, (int)sizeof(PRO_CBN)) ? "ok" : "DIFFERENT", SameBytes(A_CALLFUNC, PRO_CF, (int)sizeof(PRO_CF)) ? "ok" : "DIFFERENT");
        return 0;
    }
    Sleep(3000);
    if (!AllBytesMatch()) { LogAlways("WheelMouse %s: the game code changed during start-up. The mod does nothing.", WHEELMOUSE_VERSION); return 0; }
    bool a = InstallAt(A_CBN, (int)sizeof(PRO_CBN), (DWORD)(size_t)Hook_CBN, &g_trCBN);
    bool b = InstallAt(A_CALLFUNC, (int)sizeof(PRO_CF), (DWORD)(size_t)Hook_CF, &g_trCF);
    bool c = InstallAt(A_PROCESSEVENT, (int)sizeof(PRO_PE), (DWORD)(size_t)Hook_PE, &g_trPE);
    Log("hooks: command %s, CallFunction %s, ProcessEvent %s", a ? "ok" : "FAILED", b ? "ok" : "FAILED", c ? "ok" : "FAILED");
    if (!(a && b && c)) LogAlways("WheelMouse %s: a hook could not be installed (command %d, CallFunction %d, ProcessEvent %d).", WHEELMOUSE_VERSION, (int)a, (int)b, (int)c);
    SetupPrompts();
    CreateThread(NULL, 0, MouseThread, NULL, 0, NULL);
    return 0;
}

BOOL APIENTRY DllMain(HMODULE mod, DWORD reason, LPVOID)
{
    if (reason == DLL_PROCESS_ATTACH) {
        g_self = mod;
        DisableThreadLibraryCalls(mod);
        InitializeCriticalSection(&g_cs); InitializeCriticalSection(&g_pcs);
        QueryPerformanceFrequency(&g_qf); QueryPerformanceCounter(&g_q0);
        char path[MAX_PATH]; GetModuleFileNameA(mod, path, MAX_PATH); path[MAX_PATH - 1] = 0;
        strcpy(g_dir, path);
        char* slash = strrchr(g_dir, '\\');
        if (slash) slash[1] = 0; else g_dir[0] = 0;
        strcpy(g_ini, path);                              // WheelMouse.ini = the .asi's own name with .ini
        char* dot = strrchr(g_ini, '.'); char* sl2 = strrchr(g_ini, '\\');
        if (dot && (!sl2 || dot > sl2)) strcpy(dot, ".ini"); else strcat(g_ini, ".ini");
        _snprintf(g_logPath, MAX_PATH, "%sWheelMouse.log", g_dir); g_logPath[MAX_PATH - 1] = 0;
        CreateThread(NULL, 0, Worker, NULL, 0, NULL);
    }
    return TRUE;
}
