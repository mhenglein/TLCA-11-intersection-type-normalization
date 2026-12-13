#!/usr/bin/env bash
# Check just the decision reduction from a clean set of Lean source files.
set -euo pipefail
cd "$(dirname "$0")"
bin="$(lean --print-prefix)/bin"
version="$("$bin/lean" --version)"
[[ "$(cat lean-toolchain)" == v4.33.1 && "$version" == "Lean (version 4.33.1,"* ]] ||
  { echo "Expected Lean 4.33.1, got $version" >&2; exit 1; }
echo "$version"
work="$(mktemp -d "${TMPDIR:-/tmp}/one-equation.XXXXXXXX")"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/OneRedex" "$work/FrontierResearch"/{Trace,Marker,Probe,Extract,SSTS}
cp OneRedex/{Terms,Rules,Guard,Controls}.lean "$work/OneRedex/"
cp ../formal/FrontierResearch/{Candidates,Contexts,Tables,Sound,Complete}.lean "$work/FrontierResearch/"
for folder in Trace Marker Probe Extract SSTS; do
  cp "../formal/FrontierResearch/$folder/"*.lean "$work/FrontierResearch/$folder/"
done
cd "$work"
export LEAN_PATH="$PWD"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
for mod in OneRedex/{Terms,Rules,Guard,Controls} \
    FrontierResearch/{Candidates,Contexts,Tables,Sound,Complete} \
    FrontierResearch/Trace/{Tables,Compile,Run,Controls} \
    FrontierResearch/Marker/{Real,World,Sound,Transfer} \
    FrontierResearch/Probe/{Trees,Slots} \
    FrontierResearch/Extract/{Invert,Program,Equivalence} \
    FrontierResearch/SSTS/{Source,Columns,Word,Decode,Growth,Reduction,Controls}; do
  "$bin/lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
echo 'import FrontierResearch.SSTS.Controls' > ReductionAudit.lean
small=(Trace.accepted_unsafe Marker.Valid.safe Marker.transfer Probe.slot_typed SSTS.covered)
classical=(Probe.extract Probe.safe_iff_no_program Probe.split_safe SSTS.accepts_iff
           SSTS.reduction SSTS.reverse_correct SSTS.controls)
for name in "${small[@]}" "${classical[@]}" SSTS.single; do
  echo "#check FrontierResearch.$name" >> ReductionAudit.lean
  echo "#print axioms FrontierResearch.$name" >> ReductionAudit.lean
done
"$bin/lean" -DwarningAsError=true -o ReductionAudit.olean ReductionAudit.lean | tee ReductionAudit.log
check_axioms() {
  grep -Fxq "'FrontierResearch.$1' $2" ReductionAudit.log ||
    { echo "Unexpected axioms or missing theorem: $1" >&2; exit 1; }
}
for name in "${small[@]}"; do
  check_axioms "$name" 'depends on axioms: [propext, Quot.sound]'
done
for name in "${classical[@]}"; do
  check_axioms "$name" 'depends on axioms: [propext, Classical.choice, Quot.sound]'
done
check_axioms SSTS.single 'does not depend on any axioms'
"$bin/leanchecker" --fresh ReductionAudit
echo "Reduction: PASS (13 exact axiom checks, fresh kernel replay)"
