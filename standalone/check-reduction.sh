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
mkdir -p "$work/OneRedex" "$work/FrontierResearch"/{Trace,Marker,Probe,Extract,SSTS,Counter,Degree,Period,Guarded,Loops,Drift,Copy,Uniform,SProbe,Cube}
cp OneRedex/{Terms,Rules,Guard,Controls,Depth,Certificates,Effective}.lean "$work/OneRedex/"
cp ../formal/FrontierResearch/{Candidates,Contexts,Tables,Sound,Complete}.lean "$work/FrontierResearch/"
for folder in Trace Marker Probe Extract SSTS Counter Degree Period Guarded Loops Drift Copy Uniform SProbe Cube; do
  cp "../formal/FrontierResearch/$folder/"*.lean "$work/FrontierResearch/$folder/"
done
cd "$work"
export LEAN_PATH="$PWD"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
for mod in OneRedex/{Terms,Rules,Guard,Controls,Depth,Certificates,Effective} \
    FrontierResearch/{Candidates,Contexts,Tables,Sound,Complete} \
    FrontierResearch/Trace/{Tables,Compile,Run,Controls} \
    FrontierResearch/Marker/{Real,World,Sound,Transfer} \
    FrontierResearch/Probe/{Trees,Slots} \
    FrontierResearch/Extract/{Invert,Program,Equivalence} \
    FrontierResearch/SSTS/{Source,Columns,Word,Decode,Growth,Reduction,Controls} \
    FrontierResearch/Counter/{Machine,Table,Columns,Reads,Sim,Spend,Equivalence,Controls} \
    FrontierResearch/Counter/{Arithmetic,ListCode,Folds,ProgramCode,TypeCode,SlotCode,Compile} \
    FrontierResearch/Counter/{Blocks,BlocksLoop,BlocksExpr,BlocksExit,Diagonal} \
    FrontierResearch/Degree/{Inverse,Check,Boundary} FrontierResearch/Period/{TraceCycle,Growing} \
    FrontierResearch/Guarded/{Theory,Head,Preservation,Layers,Separation,Singleton} \
    FrontierResearch/Loops/{Sound,Check,Controls} FrontierResearch/Drift/Example \
    FrontierResearch/Copy/Identity FrontierResearch/Uniform/{Tests,Controls} \
    FrontierResearch/SProbe/{Source,Target,Tree} \
    FrontierResearch/Cube/{Rows,Tests,Meaning,Change,Order,Letters,Copies,Lift,Sound} \
    FrontierResearch/Cube/{Jobs,Ordinary,Tree,Safety,Controls}; do
  "$bin/lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
cat > ReductionAudit.lean <<'LEAN'
import FrontierResearch.SSTS.Controls
import FrontierResearch.Counter.Diagonal
import FrontierResearch.Degree.Boundary
import FrontierResearch.Period.TraceCycle
import FrontierResearch.Period.Growing
import FrontierResearch.Guarded.Singleton
import FrontierResearch.Loops.Controls
import FrontierResearch.Drift.Example
import FrontierResearch.Copy.Identity
import FrontierResearch.Uniform.Controls
import FrontierResearch.SProbe.Tree
import FrontierResearch.Cube.Controls
LEAN
pure=(SSTS.single Counter.singleton growM_not_strong Guarded.start_diverges Guarded.single_start Drift.parameter
      Copy.source Copy.fake_type Copy.cycle
      SProbe.S_typed SProbe.id_failure SProbe.tree_failure SProbe.ordinary Cube.D_path)
prop=(growM_typed growM_unsafe Guarded.start_type Guarded.reverse_control
      Guarded.single_equation Guarded.transfer_typing Loops.controls
      Uniform.function_type Uniform.alias_type Uniform.alias_cycle
      SProbe.tree_typed Cube.Tree.typed Cube.schedule_exists)
small=(Trace.accepted_unsafe Marker.Valid.safe Marker.transfer Probe.slot_typed SSTS.covered
       Degree.roundtrip Degree.image Degree.checked accepted_reaches_omega
       growTree_step growM_no_reachable_cycle
       Guarded.unsafe_rules Guarded.preserve_all Guarded.Budget.path Guarded.no_root_return
       Guarded.weak_head Guarded.separation Guarded.no_complete_cycle_test Guarded.no_omega
       Guarded.singleton_separation
       Loops.Repeats.unbounded Loops.Repeats.diverges Loops.sound Loops.of_cycle
       Loops.strict Loops.certificate_iff Loops.check_unsafe
       Drift.escaping Drift.generalize_call Drift.inhabited
       Copy.matched Copy.safe Copy.separation
       Uniform.joint Uniform.two Uniform.fundamental Uniform.valid_safe
       Uniform.safe Uniform.self_control Uniform.exact_pair
       SProbe.twice SProbe.S_passes SProbe.G_passes SProbe.all_tests
       SProbe.obstruction SProbe.excluded SProbe.solved SProbe.separation)
classical=(Probe.extract Probe.safe_iff_no_program Probe.split_safe SSTS.accepts_iff
           SSTS.reduction SSTS.reverse_correct SSTS.controls
           Counter.accepts_iff Counter.accept_table Counter.safe_iff
           Counter.controls Counter.Coding.program_inj Counter.Coding.theory_inj
           Counter.Coding.fixed Counter.Coding.diagonal Counter.precompose
           Counter.prep_controls Counter.impossible Counter.no_singleton_recognizer
           Counter.no_recognizer Counter.no_decider Degree.universal
           Degree.in_class Degree.hard Degree.controls
           covered_unsafe_omega_iff covered_unsafe_cycle_iff Loops.covered
           Cube.Expose.down Cube.sat_iff Cube.sat_arr Cube.choose_meet Cube.Change.arrow
           Cube.realize_letter Cube.match_depth Cube.accept_meet Cube.Refines.dist Cube.specialize
           Cube.across Cube.simultaneous Cube.Sound.safe Cube.s_many Cube.k_many
           Cube.s_request Cube.k_request Cube.both_inputs Cube.Tree.realized Cube.Tree.safe_iff
           Cube.nested_safe Cube.diverging_unsafe Cube.controls)
for name in "${small[@]}" "${classical[@]}" "${pure[@]}" "${prop[@]}"; do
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
for name in "${pure[@]}"; do
  check_axioms "$name" 'does not depend on any axioms'
done
for name in "${prop[@]}"; do
  check_axioms "$name" 'depends on axioms: [propext]'
done
"$bin/leanchecker" --fresh ReductionAudit
echo "Decision proof PASS (126 exact axiom checks, fresh kernel replay)"
