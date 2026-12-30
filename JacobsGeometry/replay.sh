#!/usr/bin/env bash
# Run in this directory, with Mathlib already available to Lean.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/JacobsGeometry"
export LEAN_PATH="$work:${LEAN_PATH:-}"
lean --version
lean --version | grep -q 'version 4.34.1,'
for f in JacobsGeometry/{Rays,Clocks,Extension,Direction,Mirror} JacobsGeometry; do
  echo "Compiling $f.lean"
  lean -j2 -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
  echo "Accepted $f"
done
lean -j2 -DwarningAsError=true Audit.lean | tee "$work/audit.txt"
sed -n 's/^theorem \([[:alnum:]_]*\).*/JacobsGeometry.\1/p' JacobsGeometry/*.lean | sort > "$work/expected"
sed -n "s/^'\([^']*\)' \(depends on axioms:.*\|does not depend on any axioms.*\)/\1/p" "$work/audit.txt" | sort > "$work/observed"
diff -u "$work/expected" "$work/observed"
test -s "$work/expected"
awk '/depends on axioms:/ {
  s=$0; sub(/^.*depends on axioms: /,"",s);
  gsub(/propext|Classical[.]choice|Quot[.]sound/,"",s);
  gsub(/[][ ,]/,"",s); if (length(s)) exit 1
}' "$work/audit.txt"
echo "PASS: $(wc -l < "$work/expected") named theorems checked; axiom lists within allowed set."
