# SPDX-License-Identifier: MIT
#Requires -Version 7.3
[CmdletBinding()]
param(
   [ValidateSet('all','3','8','10')][string] $Case = 'all',
   [ValidateRange(1,32)][int] $Threads = 4,
   [string] $Python = 'python'
)
$ErrorActionPreference = 'Stop'
$py = (Get-Command -Name $Python -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
$store = Join-Path ([IO.Path]::GetTempPath()) ('orchard-replay-' + [Guid]::NewGuid().ToString('N'))
New-Item -Path $store -ItemType Directory | Out-Null
Write-Output "Results stay at $store"
$check = Join-Path $PSScriptRoot 'check_full.py'
if ($Case -in '3','all') {
   Add-Type -TypeDefinition (Get-Content -LiteralPath (Join-Path $PSScriptRoot 'Count.cs') -Raw) -CompilerOptions '/optimize'
   Add-Type -TypeDefinition (Get-Content -LiteralPath (Join-Path $PSScriptRoot 'Recensus.cs') -Raw) -CompilerOptions '/optimize'
   $left = Join-Path $store 'counts'
   $right = Join-Path $store 'witnesses'
   New-Item -Path $left,$right -ItemType Directory | Out-Null
   Write-Output "03 - enumerating, first traversal ($Threads threads)"
   [Count6]::Run($left,1,31,$Threads)
   Write-Output "03 - enumerating, second traversal"
   [Recensus]::Run($right,$Threads)
   & $py -I -S -B $check 3 $store
   if ($LASTEXITCODE -ne 0) { throw 'Recount failed' }
}
if ($Case -in '8','all') {
   Add-Type -TypeDefinition (Get-Content -LiteralPath (Join-Path $PSScriptRoot 'Trade.cs') -Raw) -CompilerOptions '/optimize'
   & $py -I -S -B $check export $store
   if ($LASTEXITCODE -ne 0) { throw 'Input export failed' }
   [Trade]::Run((Join-Path $store 'lines.json'),1,12,0,(Join-Path $store 'trade.jsonl'))
   & $py -I -S -B $check 8 $store
   if ($LASTEXITCODE -ne 0) { throw 'Exchange search failed' }
}

if ($Case -in '10','all') {
   Add-Type -TypeDefinition (Get-Content -LiteralPath (Join-Path $PSScriptRoot 'Turan8.cs') -Raw) -CompilerOptions '/optimize'
   if ([Turan8]::Min(2,1) -ne 39) { throw 'Eight-point lemma failed' }
   Write-Output '10 EXTRA PASS: minimum of 2f+h on eight points is 39.'
}
