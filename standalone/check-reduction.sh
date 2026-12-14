#!/usr/bin/env bash
# Check the decision, complexity and candidate theorems from a clean set of Lean source files.
set -euo pipefail
cd "$(dirname "$0")"
bin="$(lean --print-prefix)/bin"
version="$("$bin/lean" --version)"
[[ "$(cat lean-toolchain)" == v4.33.1 && "$version" == "Lean (version 4.33.1,"* ]] ||
  { echo "Expected Lean 4.33.1, got $version" >&2; exit 1; }
echo "$version"
work="$(mktemp -d "${TMPDIR:-/tmp}/one-equation.XXXXXXXX")"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/OneRedex" "$work/FrontierResearch"/{Trace,Marker,Probe,Extract,SSTS,Counter,Degree,Period,Guarded,Loops,Drift,Copy,Uniform,SProbe,Cube,Bracket,SNDiag,Suffix,Choices,Total,Fan,Numerical,OneEquation,ShapeTest}
cp OneRedex/{Terms,Rules,Guard,Controls,Depth,Certificates,Effective}.lean "$work/OneRedex/"
cp ../formal/FrontierResearch/{Candidates,Contexts,Tables,Sound,Complete}.lean "$work/FrontierResearch/"
for folder in Trace Marker Probe Extract SSTS Counter Degree Period Guarded Loops Drift Copy Uniform SProbe Cube Bracket SNDiag Suffix Choices Total Fan Numerical OneEquation ShapeTest; do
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
    FrontierResearch/Counter/{Arithmetic,ListCode,Folds,TypeCode,ProgramCode,TraceCode,SlotCode,Compile} \
    FrontierResearch/Counter/{Blocks,BlocksLoop,BlocksExpr,BlocksExit,Diagonal} \
    FrontierResearch/Degree/{Inverse,Check,Boundary} FrontierResearch/Period/{TraceCycle,Growing} \
    FrontierResearch/Guarded/{Theory,Head,Preservation,Layers,Separation,Singleton} \
    FrontierResearch/Loops/{Sound,Check,Controls} FrontierResearch/Drift/Example \
    FrontierResearch/Copy/Identity FrontierResearch/Uniform/{Tests,Controls} \
    FrontierResearch/SProbe/{Source,Target,Tree} \
    FrontierResearch/Cube/{Rows,Tests,Meaning,Change,Order,Letters,Copies,Lift,Sound} \
    FrontierResearch/Cube/{Jobs,Ordinary,Tree,Identity,Safety,Controls} \
    FrontierResearch/Bracket/{Language,Reduction,Typing,Transfer} \
    FrontierResearch/SNDiag/{Head,Numeral,Pair,Primitive,Choice,Search,Accept} \
    FrontierResearch/Suffix/{Fixed,Iteration,Code} \
    FrontierResearch/Choices/{Run,Storage,Test} \
    FrontierResearch/SNDiag/{Family,Conflict} \
    FrontierResearch/Total/{Syntax,Calls,Encode,Simulation} \
    FrontierResearch/Fan/{Profiles,Rank,Shift,Order,Requests,Marks,Schedule,Instances} \
    FrontierResearch/Fan/{Sound,Trees,Alphabet,Closure,Safety} \
    FrontierResearch/Total/{Hardness,Examples,Matrix} \
    FrontierResearch/Numerical/{Horn,Types,Rules,Print,Read,Upper,Controls} \
    FrontierResearch/Total/Completeness \
    FrontierResearch/OneEquation/{Pack,Select,Tree,Controls,Code,Conflict,Calls,Degree,Examples} \
    FrontierResearch/ShapeTest/{Equation,Probe,Semantics,Separation,Short}; do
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
import FrontierResearch.SNDiag.Conflict
import FrontierResearch.Total.Completeness
import FrontierResearch.Total.Examples
import FrontierResearch.Numerical.Controls
import FrontierResearch.OneEquation.Conflict
import FrontierResearch.OneEquation.Examples
import FrontierResearch.ShapeTest.Separation
import FrontierResearch.ShapeTest.Short
LEAN
# BEGIN GENERATED AUDIT
pure=(
  SSTS.single
  Counter.singleton
  growM_not_strong
  Guarded.start_diverges
  Guarded.single_start
  Drift.parameter
  Copy.source
  Copy.fake_type
  Copy.cycle
  SProbe.S_typed
  SProbe.id_failure
  SProbe.tree_failure
  SProbe.ordinary
  Cube.D_path
  SNDiag.num_closed
  SNDiag.descent
  Choices.sound
  SNDiag.junction
  Total.comp_typed
  Total.iter_eq_num
  Total.controls
  OneEquation.follows
  OneEquation.tuple_has
  ShapeTest.call_reduces
  ShapeTest.call_diverges
  ShapeTest.typed_call
  ShapeTest.open_call
  ShapeTest.Short.hit_app
)
prop=(
  growM_typed
  growM_unsafe
  Guarded.start_type
  Guarded.reverse_control
  Guarded.single_equation
  Guarded.transfer_typing
  Loops.controls
  Uniform.function_type
  Uniform.alias_type
  Uniform.alias_cycle
  SProbe.tree_typed
  Cube.Tree.typed
  Cube.schedule_exists
  Cube.extendColumn
  Total.tower_fun
  OneEquation.unpack
  OneEquation.safe
)
small=(
  safe_iff_no_new_terms
  Trace.accepted_unsafe
  Marker.Valid.safe
  Marker.transfer
  Probe.slot_typed
  SSTS.covered
  Degree.roundtrip
  Degree.image
  Degree.checked
  accepted_reaches_omega
  growTree_step
  growM_no_reachable_cycle
  Guarded.unsafe_rules
  Guarded.preserve_all
  Guarded.Budget.path
  Guarded.no_root_return
  Guarded.weak_head
  Guarded.separation
  Guarded.no_complete_cycle_test
  Guarded.no_omega
  Guarded.singleton_separation
  Loops.Repeats.unbounded
  Loops.Repeats.diverges
  Loops.sound
  Loops.of_cycle
  Loops.strict
  Loops.certificate_iff
  Loops.check_unsafe
  Drift.escaping
  Drift.generalize_call
  Drift.inhabited
  Copy.matched
  Copy.safe
  Copy.separation
  Uniform.joint
  Uniform.two
  Uniform.fundamental
  Uniform.valid_safe
  Uniform.safe
  Uniform.self_control
  Uniform.exact_pair
  SProbe.twice
  SProbe.S_passes
  SProbe.G_passes
  SProbe.all_tests
  SProbe.obstruction
  SProbe.excluded
  SProbe.solved
  SProbe.separation
  Bracket.bind_width
  Bracket.closed
  Bracket.bind_steps
  Bracket.compile_steps
  Bracket.bind_type
  Bracket.compiled
  Bracket.exact_sn
  Bracket.closed_iff
  Bracket.preserves_application
  SNDiag.Hop.back
  SNDiag.call
  SNDiag.num_ok
  SNDiag.pair_ok
  SNDiag.tick_ok
  SNDiag.represent
  SNDiag.choose_path
  SNDiag.entry_closed
  SNDiag.round_move
  SNDiag.worker_sn
  SNDiag.witness
  SNDiag.stops
  SNDiag.search_iff
  SNDiag.at_two
  SNDiag.never
  Suffix.count_up
  Suffix.move
  SNDiag.of_test
  Total.search_at
  Total.iter_steps
  Total.calls
  Total.trial_prim
  Numerical.grab_prim
  Numerical.check_prim
  Numerical.certified
  Numerical.primitive
  OneEquation.take_left
  OneEquation.take_right
  OneEquation.Reaches.apply
  OneEquation.Reaches.strong
  OneEquation.empty
  ShapeTest.augmented_unsafe
  ShapeTest.idem_model
  ShapeTest.idem_safe
  ShapeTest.no_model
  ShapeTest.arrow_typing
  ShapeTest.apply_inert
  ShapeTest.clean_arrow
  ShapeTest.quiet_stable
  ShapeTest.clean_stable
  ShapeTest.Guard.ren
  ShapeTest.joint_quiet
  ShapeTest.stable_read
  ShapeTest.respects
  ShapeTest.interpret
  ShapeTest.safe_of_agree
  ShapeTest.probe
  ShapeTest.quiet_result
  ShapeTest.accepts
  ShapeTest.agrees
  ShapeTest.safe
  ShapeTest.separation
  ShapeTest.not_necessary
  ShapeTest.not_typable
  ShapeTest.identity_excluded
  ShapeTest.union_unsafe
  ShapeTest.Short.observe
  ShapeTest.Short.probe
  ShapeTest.Short.accepts
  ShapeTest.Short.respects
  ShapeTest.Short.interpret
  ShapeTest.Short.safe
  ShapeTest.Short.separation
  ShapeTest.Short.union_unsafe
  ShapeTest.Short.union_loop
  ShapeTest.Short.index_matters
)
classical=(
  Probe.extract
  Probe.safe_iff_no_program
  Probe.split_safe
  SSTS.accepts_iff
  SSTS.reduction
  SSTS.reverse_correct
  SSTS.controls
  Counter.accepts_iff
  Counter.accept_table
  Counter.safe_iff
  Counter.controls
  Counter.Coding.program_inj
  Counter.Coding.theory_inj
  Counter.Coding.fixed
  Counter.Coding.diagonal
  Counter.precompose
  Counter.prep_controls
  Counter.impossible
  Counter.no_singleton_recognizer
  Counter.no_recognizer
  Counter.no_decider
  Degree.universal
  Degree.in_class
  Degree.hard
  Degree.controls
  covered_unsafe_omega_iff
  covered_unsafe_cycle_iff
  Loops.covered
  Cube.Expose.down
  Cube.sat_iff
  Cube.sat_arr
  Cube.choose_meet
  Cube.Change.arrow
  Cube.realize_letter
  Cube.match_depth
  Cube.accept_meet
  Cube.Refines.dist
  Cube.specialize
  Cube.across
  Cube.simultaneous
  Cube.column_substitution
  Cube.Sound.safe
  Cube.s_many
  Cube.k_many
  Cube.s_request
  Cube.k_request
  Cube.both_inputs
  Cube.Tree.realized
  Cube.Tree.safe_iff
  Cube.nested_safe
  Cube.diverging_unsafe
  Cube.controls
  Bracket.reduction
  Bracket.controls
  Suffix.app_code
  Suffix.fixed
  Suffix.numeral
  Suffix.printer
  Suffix.controls
  Choices.complete
  Choices.read_reg
  Choices.write_reg
  Choices.select_code
  Choices.tick_code
  Choices.primitive
  Choices.exact_test
  Choices.controls
  SNDiag.family_code
  SNDiag.family_safe
  SNDiag.exact_family
  SNDiag.simulation
  SNDiag.reduction
  SNDiag.conflict
  SNDiag.no_tree_recognizer
  SNDiag.no_unsafe_recognizer
  SNDiag.missed
  Total.pairApply_at
  Total.binary_test
  Total.binary
  Total.encode
  Cube.Fan.View.down
  Cube.Fan.holds_iff
  Cube.Fan.holds_arr
  Cube.Fan.split_meet
  Cube.Fan.Shift.arrow
  Cube.Fan.Leq.dist
  Cube.Fan.Leq.request
  Cube.Fan.Leq.top
  Cube.Fan.restore
  Cube.Fan.Leq.collect
  Cube.Fan.read_job
  Cube.Fan.test_jobs
  Cube.Fan.give_job
  Cube.Fan.give_two
  Cube.Fan.specialize_pair
  Cube.Fan.plentiful
  Cube.Fan.leaf_s
  Cube.Fan.leaf_k
  Cube.Fan.req_s
  Cube.Fan.req_k
  Cube.Fan.Models.equal
  Cube.Fan.restore_rules
  Cube.Fan.fundamental
  Cube.Fan.Models.safe
  Cube.Fan.Profile.call
  Cube.Fan.Profile.apply
  Cube.Fan.assign_tree
  Total.rich_model
  Total.instance_at
  Total.All.start
  Total.All.shift
  Total.All.finish
  Total.All.realized
  Total.all_safe
  Total.all_iff
  Total.instance_iff
  Total.reduction
  Total.hard
  Total.sections
  Total.trial_iff
  Total.unbounded
  Total.examples
  Numerical.verified
  Numerical.proof_prefix
  Numerical.exact_check
  Numerical.controls
  Numerical.tm_inj
  Numerical.print_list
  Numerical.print_equal
  Numerical.print_has
  Numerical.print_subject
  Numerical.rules_work
  Numerical.read_back
  Numerical.list_iff
  Numerical.subject_iff
  Numerical.inclusion_iff
  Numerical.compare_iff
  Numerical.upper
  Numerical.examples
  Total.register_of_primitive
  Total.primitive_of_acceptance
  Total.register_iff
  Total.member
  Total.pi_two_complete
  Total.register_complete
  OneEquation.filler
  OneEquation.Moves.left
  OneEquation.Moves.right
  OneEquation.Moves.member
  OneEquation.select
  OneEquation.Reaches.use
  OneEquation.tree
  OneEquation.tree_iff
  OneEquation.strong_iff
  OneEquation.overlap
  OneEquation.repeated
  OneEquation.discarded
  OneEquation.controls
  OneEquation.packed
  OneEquation.printer
  OneEquation.no_packed_recognizer
  OneEquation.no_unsafe_singleton_recognizer
  OneEquation.missed
  OneEquation.tower_reaches
  OneEquation.all_calls
  OneEquation.rules_iff
  OneEquation.on_list
  OneEquation.shape_iff
  OneEquation.membership
  OneEquation.reduction
  OneEquation.pi_two_complete
  OneEquation.register_complete
  OneEquation.syntax_controls
  OneEquation.trial_controls
)
# END GENERATED AUDIT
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
# The replay subprocess also needs the pinned lean outside the source tree.
PATH="$bin:$PATH" "$bin/leanchecker" --fresh ReductionAudit
count=$((${#small[@]} + ${#classical[@]} + ${#pure[@]} + ${#prop[@]}))
echo "Decision proof PASS ($count exact axiom checks, fresh kernel replay)"
