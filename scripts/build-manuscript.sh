#!/usr/bin/env bash
set -euo pipefail
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1796515200}"
export FORCE_SOURCE_DATE=1
cd "$root/manuscript"
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error manuscript.tex
