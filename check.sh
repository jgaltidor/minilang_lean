#!/bin/sh
# Check every proof with Lean: build every module (the core files, the examples
# and the exercise) with Lake, then run #print axioms on every theorem, and
# fail if any relies on sorry or on an axiom other than Lean's three standard
# ones (propext, Quot.sound, Classical.choice). The exercise starter is built
# but not checked for axioms, since it is meant to use sorry until a student
# fills it in.
# Exits non-zero if Lean rejects anything.
set -eu
cd "$(dirname "$0")"

lake build || { echo "lean-check: FAILED" >&2; exit 1; }

files="MiniLang/*.lean Examples/*.lean Exercises/NumSubtype/Solution.lean"
tmp=.lake/check
mkdir -p "$tmp"

# Lean module name of a file: MiniLang/Typing.lean -> MiniLang.Typing
module() { echo "$1" | sed -e 's/\.lean$//' -e 's|/|.|g'; }

{
  for f in $files; do echo "import $(module "$f")"; done
  for f in $files; do
    ns=$(sed -n 's/^namespace \([A-Za-z0-9_.]*\).*/\1/p' "$f" | head -n 1)
    grep -oE '^theorem[[:space:]]+[A-Za-z0-9_'"'"']+' "$f" |
      awk -v ns="$ns" '{ print "#print axioms " ns "." $2 }'
  done
} > "$tmp/Axioms.lean"

lake env lean "$tmp/Axioms.lean" > "$tmp/out.txt" 2>&1 || { cat "$tmp/out.txt"; exit 1; }

checked=$(grep -c '^#print axioms' "$tmp/Axioms.lean")
bad=$(grep -v -e 'does not depend on any axioms' \
              -e 'depends on axioms: \[\(propext\|Quot\.sound\|Classical\.choice\)\(, \(propext\|Quot\.sound\|Classical\.choice\)\)*\]' \
              "$tmp/out.txt" || true)
if [ -n "$bad" ]; then
  printf '%s\n' "$bad"
  echo "lean-check: FAILED: some theorems rely on sorry or on a nonstandard axiom (see above)" >&2
  exit 1
fi
used=$(grep -c 'depends on axioms' "$tmp/out.txt" || true)
echo "lean-check: all files OK ($checked theorems checked; none uses sorry, $used use standard axioms)"
