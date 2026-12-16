#!/usr/bin/env bash
# Build this library against a built copy of project-06 without Lake, then print the axioms.
#
#   ./build.sh PATH/TO/project-06
#
# Each module is compiled by `lean -o`, in dependency order, with LEAN_PATH listing the build
# directories of project-06 and of its packages (Mathlib and its dependencies) and this
# repository's own output directory `.lake/build/lib/lean`. Nothing in project-06 is written.
# Then `Axioms.lean` is elaborated and every declaration it lists must depend on exactly
# propext, Classical.choice and Quot.sound.
set -euo pipefail

if [ $# -lt 1 ] || [ ! -d "$1" ]; then
  echo "usage: $0 PATH/TO/project-06" >&2; exit 2
fi
P06="$(cd "$1" && pwd)"
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"

# The toolchain is the one in ./lean-toolchain (Lean v4.34.1), the toolchain of project-06.
if ! lean --version | grep -q 'version 4\.34\.1'; then
  echo "error: lean is not v4.34.1: $(lean --version)" >&2; exit 1
fi
if [ ! -f "$P06/.lake/build/lib/lean/Statements/EffectiveMordellSharpProvedB.olean" ]; then
  echo "error: $P06 has no built Statements.EffectiveMordellSharpProvedB;" \
       "run 'lake exe cache get && lake build Statements.EffectiveMordellSharpProvedB' there first" >&2
  exit 1
fi

OUT=.lake/build/lib/lean
LP=""
for pkg in "$P06"/.lake/packages/*/; do LP="$LP${pkg}.lake/build/lib/lean:"; done
export LEAN_PATH="$LP$P06/.lake/build/lib/lean:$HERE/$OUT"

# Dependency order (each module after everything it imports).
MODULES="Smale5.Defs Smale5.Forms Smale5.GaussNonsplit Smale5.Box Smale5.Siegel Smale5.Singular
  Smale5.D6 Smale5.Poles Smale5.Param Smale5.Main Smale5.FunctionFieldGenus Smale5.FunctionFieldPoles
  Smale5.AbsIrredDescent Smale5.FunctionFieldLift Smale5.Closed Smale5"

rm -rf .lake/build
mkdir -p "$OUT/Smale5"
start=$(date +%s)
n=0
for m in $MODULES; do
  rel="${m//.//}"
  s=$(date +%s)
  lean -o "$OUT/$rel.olean" -i "$OUT/$rel.ilean" "$rel.lean"
  n=$((n + 1))
  echo "built $m ($(( $(date +%s) - s )) s)"
done
echo "build: $n modules, $(( $(date +%s) - start )) s"

# Axioms: every '#print axioms' line must report exactly the three standard axioms.
expected=$(grep -c '^#print axioms' Axioms.lean)
out=$(lean Axioms.lean)
echo "$out"
good=$(printf '%s\n' "$out" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" || true)
total=$(printf '%s\n' "$out" | grep -c "depends on axioms" || true)
if [ "$good" -ne "$expected" ] || [ "$total" -ne "$expected" ]; then
  echo "AXIOMS: FAIL ($good of $expected declarations with the three standard axioms only)" >&2; exit 1
fi
echo "AXIOMS: OK ($good of $expected declarations depend only on propext, Classical.choice, Quot.sound)"

