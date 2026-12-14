#!/usr/bin/env bash
# No Lake manifest, network fetches, Python packages or precompiled project files.
set -euo pipefail
cd "$(dirname "$0")"
bin="$(lean --print-prefix)/bin"
version="$("$bin/lean" --version)"
[[ "$(cat lean-toolchain)" == v4.33.1 && "$version" == "Lean (version 4.33.1,"* ]] ||
  { echo "Expected Lean 4.33.1, got $version" >&2; exit 1; }
echo "$version"
work="$(mktemp -d "${TMPDIR:-/tmp}/one-redex.XXXXXXXX")"
trap 'rm -rf "$work"' EXIT
mkdir "$work/OneRedex"
cp OneRedex/*.lean "$work/OneRedex/"
cp OneRedex.lean Audit.lean "$work/"
cd "$work"
export LEAN_PATH="$PWD"

for mod in OneRedex/{Terms,Rules,Guard,Optimal,Controls,Certificates,Depth,Effective} OneRedex Audit; do
  "$bin/lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
done
for name in finite_iff make_probe finite_three_iff sharp_probe sharp_example \
    Effective.{mem_next,stops_succ,strong_iff,finite_test_iff,loop_control}; do
  grep -Fxq "'FrontierResearch.$name' depends on axioms: [propext, Quot.sound]" Audit.log ||
    { echo "Unexpected axioms or missing theorem: $name" >&2; exit 1; }
done
for name in Effective.{conversion_iff,derivation_iff,finite_controls}; do
  grep -Fxq "'FrontierResearch.$name' depends on axioms: [propext]" Audit.log ||
    { echo "Unexpected axioms or missing theorem: $name" >&2; exit 1; }
done
for name in two_steps_force_strong two_example; do
  grep -Fxq "'FrontierResearch.$name' does not depend on any axioms" Audit.log ||
    { echo "Unexpected axioms or missing theorem: $name" >&2; exit 1; }
done
# The replay subprocess also needs the pinned lean outside the source tree.
PATH="$bin:$PATH" "$bin/leanchecker" --fresh Audit
echo "Standalone proof: PASS (15 exact axiom checks, fresh kernel replay)"
