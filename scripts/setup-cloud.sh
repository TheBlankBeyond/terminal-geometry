#!/usr/bin/env bash
set -euo pipefail
trap 'printf "setup failed at line %s\n" "$LINENO" >&2' ERR
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root/lean"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
for dependency in git python3; do
  command -v "$dependency" >/dev/null || { echo "Missing: $dependency" >&2; exit 1; }
done
if ! command -v elan >/dev/null; then
  if [[ "${GENESIS_INSTALL_ELAN:-0}" != 1 ]]; then
    echo "Install Elan by the approved platform method, or opt in with GENESIS_INSTALL_ELAN=1." >&2
    exit 1
  fi
  command -v curl >/dev/null || { echo "curl is required to install Elan" >&2; exit 1; }
  installer="$(mktemp)"
  trap 'rm -f -- "$installer"' EXIT
  curl --fail --silent --show-error --location https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$installer"
  sh "$installer" -y --no-modify-path --default-toolchain none
fi
toolchain="$(tr -d '\r\n' < lean-toolchain)"
elan toolchain install "$toolchain"
# Lake materializes the existing lock when loading the workspace.
# Intentionally avoid 'lake update', which can resolve new dependencies.
lake env lean --version
if [[ "${GENESIS_SKIP_CACHE:-0}" != 1 ]]; then
  lake exe cache get
fi
bash "$root/scripts/build-lean.sh"

