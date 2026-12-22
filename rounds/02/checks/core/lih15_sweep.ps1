# PowerShell 7.4+ (.NET 8 or later), no third-party packages. The sweep may take several minutes.
[CmdletBinding()]
param([ValidateRange(1,16)][int]$Workers=6)
$ErrorActionPreference="Stop"
if ($PSVersionTable.PSVersion -lt [version]"7.4") { throw "PowerShell 7.4+ required" }
if ($null -eq ('OrchardVerify.Sweep' -as [type])) {
    Add-Type -Path (Join-Path -Path $PSScriptRoot -ChildPath 'lih15_second.cs') -CompilerOptions '/optimize'
}
[OrchardVerify.Sweep]::Run("44 45 51 52 53 60 61 62 70 71 80 90 54 63 72 81",$Workers,$false)
