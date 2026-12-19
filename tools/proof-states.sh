#!/usr/bin/env bash
# Print the goals before and after each tactic of the proofs in a Lean file:
# what the Lean Infoview shows as you move through a proof. Used by the
# /walkthrough Claude Code skill, and handy on its own.
#
#   tools/proof-states.sh FILE [NAME]
#
# FILE is a .lean file of this project; NAME, if given, limits the output to
# the proof of that theorem (`preservation` or `MiniLang.preservation`). Run
# it from anywhere in the repository. Without `lake` on the PATH, it runs
# itself in the minilang-lean Docker image (see the README's Quick start to
# build it). The work is done by tools/ProofStates.lean.
set -euo pipefail

usage() { echo "usage: tools/proof-states.sh FILE [NAME]" >&2; exit 2; }
[ $# -ge 1 ] && [ $# -le 2 ] || usage

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
file="$1"; name="${2:-}"
case "$file" in /*) ;; *) file="$PWD/$file" ;; esac
[ -f "$file" ] || { echo "proof-states: no such file: $1" >&2; exit 2; }
rel="${file#"$root"/}"

if ! command -v lake >/dev/null 2>&1; then
  command -v docker >/dev/null 2>&1 \
    || { echo "proof-states: need lake or docker on the PATH" >&2; exit 2; }
  exec docker run --rm -v "$root":/workdir minilang-lean \
    tools/proof-states.sh "$rel" ${name:+"$name"}
fi

cd "$root"
# Build the modules FILE imports. A broken FILE fails the build; its
# imports are still built, and ProofStates.lean reports the error.
lake build -q >/dev/null 2>&1 || true
exec lake env lean --run tools/ProofStates.lean "$rel" ${name:+"$name"}
