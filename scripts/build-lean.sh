#!/usr/bin/env bash
set -euo pipefail
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
cd "$root/lean"
command -v lake >/dev/null || { echo "Lake unavailable; run scripts/setup-cloud.sh first." >&2; exit 1; }
version="$(lake env lean --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.19.0,"* ]] || { echo "Unexpected Lean version" >&2; exit 1; }
python3 - <<'PY'
import json
import subprocess
from pathlib import Path

lock = json.loads(Path("lake-manifest.json").read_text())
for package in lock["packages"]:
    path = Path(lock["packagesDir"]) / package["name"]
    if not (path / ".git").exists():
        raise SystemExit(f"Missing locked Git checkout: {path}")
    revision = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if revision != package["rev"]:
        raise SystemExit(f"Revision mismatch: {package['name']}: {revision}")
PY
lake build
bash "$root/scripts/audit-formalization.sh"

