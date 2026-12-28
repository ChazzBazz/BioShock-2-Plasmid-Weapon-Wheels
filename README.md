# WheelMouse - mouse-controlled plasmid and weapon wheels for BioShock 2

The PC version of BioShock 2 (2010) only lets you use the plasmid wheel and the weapon wheel with a controller.
WheelMouse is an ASI plugin that lets you open either wheel with a key and pick a slice with the **mouse**:

- **Hold** the wheel key to open the wheel.
- **Move the mouse** towards the slice you want.
- **Release** the key to choose it.

The prompts next to the open wheel show your own keys instead of Xbox buttons.

Does not replace any game files. It works by running the game's own wheel commands usually reserved for a controller.

Playing BioShock 2 Remastered? Use [WheelMouseHD](https://github.com/ChazzBazz/BioShock-2-Remastered-Plasmid-Weapon-Wheels) instead.

**Code written by Claude, directed/tested by a human**

## Requirements

- BioShock 2 (2010), **Steam version**. Tested in English. Other languages and regions should work but haven't been tested.
- The mod checks the game's code at start-up and does nothing if it does not match so it cannot change anything on a build it was not made for.
- [Ultimate ASI Loader](https://github.com/ThirteenAG/Ultimate-ASI-Loader) A 32bit version, mod was built using dinput8.dll

## Install

1. Install Ultimate ASI Loader next to `Bioshock2.exe` in steamapps\common\BioShock 2\SP\Builds\Binaries
2. Put `WheelMouse.asi` and `WheelMouse.ini` next to `Bioshock2.exe`
3. Start the game.

Uninstall: delete `WheelMouse.asi` and `WheelMouse.ini` and the ASI Loader

## Settings

Everything is in `WheelMouse.ini`, which explains each setting and lists its default. The file is read again every time a
wheel opens, so you can edit it while the game runs.

| Setting | Default | What it does |
| --- | --- | --- |
| `PlasmidWheelKey` | TAB | Key that opens the plasmid wheel |
| `WeaponWheelKey` | E | Key that opens the weapon wheel |
| `Sensitivity` | 0.005 | How far the pointer moves per mouse count |
| `Deadzone` | 0.25 | How far from the centre before a slice is highlighted |
| `SteerDelayMs` | 0 | Delay before the mouse starts steering after the wheel opens |
| `HoldDelayMs` | 0 | Hold time before the wheel opens (so a quick tap does nothing) |
| `MouseFixKey` | NONE | Optional: removes the game's mouse acceleration and smoothing after a load |
| `InjectBioAmmoKey` | NONE | Optional: key that injects an EVE hypo |
| `KeyPrompts` | 1 | Shows your own keys in the prompts next to an open wheel (0 = leave the game's prompts alone) |

Pick wheel keys that are not already used for something in the game's controls, or unbind them there first.

The side mouse buttons and number pad have no picture in the game, so their prompts show as text, like [MOUSE 5].

## Building from source

You only need this if you want to build `WheelMouse.asi` yourself instead of using the release.

1. Click the green **Code** button on this page, then **Download ZIP**, and unzip it.
2. Install [Visual Studio Community](https://visualstudio.microsoft.com/vs/community/) (free) and tick the
   **Desktop development with C++** workload in the installer.
3. Double-click `build_wheelmouse.bat`. It finds Visual Studio and builds the 32-bit `WheelMouse.asi` in the same folder.

Your build will not have the same SHA-256 as the release file (builds embed small details such as a timestamp),
but it is built from the same source.

## What it does (for anyone who wants to check)

- At start-up it waits until the game's code is in memory, then compares the bytes at three known addresses with the
  expected ones. If anything differs, it does nothing.
- If they match, it hooks those three game functions. It uses them to find the game's player controller and HUD, and to
  run the game's own wheel commands (`OpenAbilityMenu`, `OpenWeaponMenu`, `CloseAbilityMenu`, `CloseWeaponMenu`).
- For the prompts, it looks up which keys you have bound in the game and changes the text next to the open wheel. This uses
  one more hook with its own check: if that part of the game does not match, only the prompts are switched off.
- It reads the wheel keys with `GetAsyncKeyState`, only while the game is in front.
- A low-level mouse hook adds up mouse movement, and that is used only while a wheel is open.
- Nothing is recorded, saved or sent anywhere.
- While a wheel is open it writes the direction of the mouse pointer into the game's stick values, so the wheel highlights the slice.
- It never touches the network, the registry or any file other than its own ini and, if you turn `Log` on, `WheelMouse.log`.

## Credits
- Code written by Claude, directed/tested by a human
- Thanks to ThirteenAG for Ultimate ASI Loader

## Antivirus

A few heuristic scanners flag the `.asi` on VirusTotal. This is expected for this kind of plugin: it hooks the game, patches
code in memory, reads keys and has a mouse hook, which is also how some malware behaves. The full source is in this
repository so you can read it or build the file yourself.

## Licence

MIT, see `LICENSE`.

BioShock is a trademark of its owners. This project is not affiliated with or endorsed by them, and contains no game
files or game code.
