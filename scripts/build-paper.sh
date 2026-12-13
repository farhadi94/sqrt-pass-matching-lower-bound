#!/bin/sh
# Build next to the target so replacing a successful PDF is atomic.
set -eu
cd "$(dirname "$0")/../paper"

work=$(mktemp -d .build.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp main.tex refs.bib "$work/"

# A stable timestamp makes repeated builds comparable. Override with
# SOURCE_DATE_EPOCH to use a different publication timestamp.
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1797125465}"
(
  cd "$work"
  tectonic --keep-logs --keep-intermediates main.tex
  test -s main.pdf
  test -s main.bbl
  if grep -E 'Overfull|LaTeX Warning|Package .* Warning|Missing character:|^!' main.log ||
     grep -Ei 'Warning--|error message|couldn.t open' main.blg
  then
    echo "Fix the LaTeX or bibliography diagnostics above." >&2
    exit 1
  fi
)
mv "$work/main.pdf" main.pdf
echo 'Built paper/main.pdf'
