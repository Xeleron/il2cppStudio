@echo off
setlocal enabledelayedexpansion
pushd "%~dp0"

set "BUILD_AOT=0"
if /i "%~1"=="--aot" set "BUILD_AOT=1"

echo === Il2CppStudio Release Build (v2.5.0) ===

if exist "dist" (
    echo Cleaning dist\ ...
    rmdir /s /q "dist"
    if !errorlevel! neq 0 goto :fail
)
mkdir "dist"
if !errorlevel! neq 0 goto :fail

for %%R in (win-x64 win-arm64 linux-x64 linux-arm64 osx-x64 osx-arm64) do (
    echo.
    echo --- Publishing [%%R] GUI ---
    dotnet publish "src\Il2CppStudio.Gui\Il2CppStudio.Gui.csproj" -c Release -r %%R --self-contained true -o "dist\%%R"
    if !errorlevel! neq 0 goto :fail

    echo --- Publishing [%%R] CLI ---
    dotnet publish "src\Il2CppStudio.Cli\Il2CppStudio.Cli.csproj" -c Release -r %%R --self-contained true -o "dist\%%R"
    if !errorlevel! neq 0 goto :fail
)

echo.
echo --- Building [android-arm64] APK ---
dotnet build "src\Il2CppStudio.Android\Il2CppStudio.Android.csproj" -c Release
if !errorlevel! neq 0 goto :fail
rem No release keystore is configured in this repo: the APK is debug-key signed and named
rem accordingly. Configure AndroidSigningKeyStore/AndroidSigningKeyAlias (outside the repo)
rem for a release-signed build; never commit keystores or passwords.
if not exist "dist\android-arm64\com.il2cppstudio.app-debug-signed.apk" if not exist "dist\android-arm64\com.il2cppstudio.app-release-signed.apk" (
    echo ERROR: Expected APK not found in dist\android-arm64\
    goto :fail
)

if "%BUILD_AOT%"=="1" (
    echo.
    echo --- Publishing [win-x64] CLI ^(Native AOT^) ---
    dotnet publish "src\Il2CppStudio.Cli\Il2CppStudio.Cli.csproj" -c Release -r win-x64 -p:PublishAot=true -o "dist\win-x64-aot"
    if !errorlevel! neq 0 goto :fail
)

echo.
echo === Release Artifacts Summary ===
for %%R in (win-x64 win-arm64) do (
    echo   %%R : dist\%%R\Il2CppStudio.Gui.exe + dist\%%R\il2cppstudio.exe
)
for %%R in (linux-x64 linux-arm64 osx-x64 osx-arm64) do (
    echo   %%R : dist\%%R\Il2CppStudio.Gui + dist\%%R\il2cppstudio
)
for %%F in ("dist\android-arm64\*.apk") do (
    echo   android-arm64 : %%~fF ^(%%~zF bytes^)
)
if "%BUILD_AOT%"=="1" (
    echo   win-x64-aot   : dist\win-x64-aot\il2cppstudio.exe ^(Native AOT^)
)
echo.
echo --- SHA-256 hashes ^(dist\SHA256SUMS.txt^) ---
if exist "dist\SHA256SUMS.txt" del "dist\SHA256SUMS.txt"
for /r "dist" %%F in (*.exe *.apk Il2CppStudio.Gui il2cppstudio) do (
    certutil -hashfile "%%F" SHA256 | findstr /r /v "hash CertUtil" >> "dist\SHA256SUMS.txt"
    echo %%F >> "dist\SHA256SUMS.txt"
)
echo Desktop artifacts are unsigned/unnotarized; verify hashes before use.
echo.
echo All 7 Release targets succeeded.
popd
endlocal
exit /b 0

:fail
echo.
echo ERROR: Release build failed.
popd
endlocal
exit /b 1
