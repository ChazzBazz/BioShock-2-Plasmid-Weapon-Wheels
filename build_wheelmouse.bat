@echo off
rem Double-click to build WheelMouse.asi (32-bit). Needs Visual Studio with the C++ tools (the free Community edition is fine).
cd /d "%~dp0"

where cl >nul 2>nul
if %errorlevel%==0 goto build

set "VSWHERE=%ProgramFiles(x86)%\Microsoft Visual Studio\Installer\vswhere.exe"
if not exist "%VSWHERE%" goto novs
for /f "usebackq delims=" %%i in (`"%VSWHERE%" -latest -products * -property installationPath`) do set "VSROOT=%%i"
if not defined VSROOT goto novs
call "%VSROOT%\VC\Auxiliary\Build\vcvars32.bat" >nul
if errorlevel 1 goto novs

:build
echo Building 32-bit WheelMouse.asi ...
rc /nologo WheelMouse.rc
if errorlevel 1 goto failed
cl /nologo /O2 /MT /LD /EHsc WheelMouse.cpp WheelMouse.res /link /OUT:WheelMouse.asi user32.lib
if errorlevel 1 goto failed
echo.
echo Build finished: WheelMouse.asi is in this folder.
goto done

:failed
echo.
echo BUILD FAILED. Copy the error lines above and send them over.

:done
pause
goto :eof

:novs
echo Could not find Visual Studio. Open the "x86 Native Tools Command Prompt for VS" instead,
echo cd to this folder, and run build_wheelmouse.bat from there.
pause
