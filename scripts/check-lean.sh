#!/bin/sh
# Run from any directory. Pass --replay for a second kernel check of the project modules.
set -eu
cd "$(dirname "$0")/.."

case "$#:${1-}" in
  0:) replay=no ;;
  1:--replay) replay=yes ;;
  *) printf '%s\n' 'Usage: scripts/check-lean.sh [--replay]' >&2; exit 2 ;;
esac

if ! command -v lake >/dev/null 2>&1 && [ -x "$HOME/.elan/bin/lake" ]; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi

lake build
lake env lean scripts/Audit.lean
if [ "$replay" = yes ]; then
  # Without a target, leanchecker guesses from the package name.
  # The library has a different name. Check it and all its submodules.
  LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" lake env leanchecker --verbose Matching
fi
