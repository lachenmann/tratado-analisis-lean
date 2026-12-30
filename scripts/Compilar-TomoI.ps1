#requires -Version 5.1
<#
.SYNOPSIS
Compila el tomo I desde esta copia de Git. Sin opciones verifica tambien los cotejos y las auditorias.
.PARAMETER SoloCompilar
Ejecuta unicamente lake build, conservando la cache de Lean.
#>
[CmdletBinding()]
param([switch]$SoloCompilar)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent $PSScriptRoot

function Invoke-TomoCommand {
    param([string]$Program, [string[]]$Arguments, [string]$Log)
    Write-Host "Ejecutando $Program $($Arguments -join ' ')"
    & $Program @Arguments 2>&1 | Tee-Object -FilePath $Log |
        ForEach-Object {
            if ("$_" -match '^(Strict:|Kernel audit:|PASS|Build completed|error:|.*\[\d+/\d+\] Built )') {
                Write-Host "$_"
            }
        }
    $result = $LASTEXITCODE
    if ($result -ne 0) {
        Get-Content -LiteralPath $Log -Tail 30 | ForEach-Object { Write-Host $_ }
        throw "Fallo de $Program (codigo $result). Registro: $Log"
    }
}

$consoleEncoding = [Console]::OutputEncoding
Push-Location -LiteralPath $root
try {
    # Python -X utf8 y Lake escriben en UTF-8 incluso en una consola CP850.
    [Console]::OutputEncoding = [System.Text.UTF8Encoding]::new($false)
    $lake = (Get-Command lake -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
    if (-not $SoloCompilar) {
        $null = Get-Command git -CommandType Application -ErrorAction Stop
        $python = (Get-Command python -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
        $options = @('-B', '-X', 'utf8', '-u')
    }

    $logs = Join-Path $root ('.verification/tomo-I-' + (Get-Date -Format 'yyyyMMdd-HHmmss-fff'))
    $null = New-Item -ItemType Directory -Path $logs -Force
    Write-Host "Registros: $logs"
    if (-not $SoloCompilar) {
        Invoke-TomoCommand $python ($options + 'scripts/check_tomo_i.py') (Join-Path $logs 'cotejo.log')
    }
    Invoke-TomoCommand $lake @('build') (Join-Path $logs 'lake.log')
    if ($SoloCompilar) {
        Write-Host 'Compilacion terminada. Se omitieron las auditorias.'
    } else {
        Invoke-TomoCommand $python ($options + 'scripts/check_release_v020.py') (Join-Path $logs 'auditoria.log')
        Invoke-TomoCommand $python ($options + 'scripts/check_demostraciones.py') (Join-Path $logs 'demostraciones.log')
        Write-Host 'PASS: tomo I compilado y verificado.'
    }
} finally {
    Pop-Location
    [Console]::OutputEncoding = $consoleEncoding
}
