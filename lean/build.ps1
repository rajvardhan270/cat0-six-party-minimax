$ErrorActionPreference = "Stop"
$leanRoot = Split-Path -Parent $MyInvocation.MyCommand.Path
$repoRoot = Split-Path -Parent (Split-Path -Parent $leanRoot)
$pkgBase = Join-Path $repoRoot "graph-spectrum\lean\.lake\packages"
$buildLib = Join-Path $leanRoot ".lake\build\lib\lean"
New-Item -ItemType Directory -Force (Join-Path $buildLib "EuclideanTensors") | Out-Null

$depPaths = Get-ChildItem $pkgBase -Directory | ForEach-Object { Join-Path $_.FullName ".lake\build\lib\lean" } | Where-Object { Test-Path $_ }
$env:LEAN_PATH = (@($buildLib) + $depPaths) -join ";"
$leanExe = Join-Path $env:USERPROFILE ".elan\bin\lean.exe"

Write-Output "[1/3] Compiling EuclideanTensors/CATZeroSubadditivity.lean..."
& $leanExe --root="$leanRoot" (Join-Path $leanRoot "EuclideanTensors\CATZeroSubadditivity.lean") -o (Join-Path $buildLib "EuclideanTensors\CATZeroSubadditivity.olean")
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Output "[2/3] Compiling EuclideanTensors/EuclideanPriceBridge.lean..."
& $leanExe --root="$leanRoot" (Join-Path $leanRoot "EuclideanTensors\EuclideanPriceBridge.lean") -o (Join-Path $buildLib "EuclideanTensors\EuclideanPriceBridge.olean")
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Output "[3/3] Checking EuclideanTensors.lean & printing axioms..."
& $leanExe --root="$leanRoot" (Join-Path $leanRoot "EuclideanTensors.lean") -o (Join-Path $buildLib "EuclideanTensors.olean")
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
Write-Output "BUILD_SUCCESS"
