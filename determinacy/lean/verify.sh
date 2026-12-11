#!/bin/bash
# Rechecks the proof. Needs git, sha256sum, and Lean's version manager elan
# (https://lean-lang.org/install/), which installs Lean 4.36.0 on first use.
# Downloads the library cslib-frontier and its dependencies (Mathlib, …) at
# the commits recorded here. Ends with "CHECK PASSED" on success.
set -uo pipefail
cd "$(dirname "$0")" || exit 1
sha256sum --quiet -c SHA256SUMS || { echo "FILES DIFFER FROM THE ARCHIVE"; exit 1; }
commit=adeb5585bec2db44c157950079c7a771bfb8f1c5
if [ ! -d cslib-frontier ]; then
  git clone https://github.com/cslib-community/cslib-frontier cslib-frontier || exit 1
  git -C cslib-frontier -c advice.detachedHead=false checkout -q $commit || exit 1
  git -C cslib-frontier apply ../library-lean-4.36.patch || exit 1
fi
[ "$(git -C cslib-frontier rev-parse HEAD)" = $commit ] || { echo "cslib-frontier is not at commit $commit"; exit 1; }
git -C cslib-frontier apply --reverse --check ../library-lean-4.36.patch || { echo "cslib-frontier differs from the commit plus the patch"; exit 1; }
cd proof || exit 1
# Optional: fetch compiled Mathlib files instead of compiling Mathlib (about an
# hour on 20 cores). Lean checks nothing again in files fetched this way.
[ "${MATHLIB_CACHE:-0}" = 1 ] && lake exe cache get
exec scripts/check.sh
