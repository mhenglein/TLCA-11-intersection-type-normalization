# Simplifying the two safety proofs

[Issue 97](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/97) · 13 December 2026 · Base bfb31758795b6cff4bf4e55856cde9476bee5c2b

Work in [the fixed system](../research/problem.md). Keep every checked statement and the earlier counterexamples.

1. Factor safety through existence of an ordinary typing of the identical term. Use both directions of ordinary completeness and the finite-context equivalence. Use that lemma in the numerical certificate argument. The result still quantifies over terms.
2. Represent the first search argument by any realization of its numeral. Prove the two implications once. Instantiate at the actual numeral, keeping the original statements. Keep the positive length of a failed round and closure under all reductions.
3. Share the header and the composition type between printer and typing. Require unchanged printed equations by definitional equality. Check zero and successor and the unbounded witness controls.
4. Separate the syntax induction from the choice of interpretation. Its inputs are candidates on finite-prefix columns, the literal arrow law and restoration of the final rules. Each interpretation must independently prove those inputs. Check the renamed substitution at the binder, variable and application. Test a tree beginning at node zero before considering replacement of the earlier proof.
5. Check import sizes and exact audits. A generalization which adds more bookkeeping than it removes or weakens the tests is not an improvement. Retain independent, smaller proofs where they help readers.

## Test and choice

The single-tree theorem also follows from the later model, even for offset zero. Give precisely the colours 16j+15 the ordinary types of the term assigned to j. Each such request has lower rank. No marked colour receives a request. The tree assignment gives the equations and substitution gives safety. This argument uses no instance of the old theorem.

The following experiment was checked with Lean 4.33.1. To repeat it after building the library, run the block in `formal` with `lake env lean --stdin`. The traversal follows constants in theorem types and bodies, counts distinct local defining modules, and ignores Lean's library. This measures proof dependencies, separately from files reached by imports.

```lean
import Lean
import FrontierResearch.Cube.Safety
import FrontierResearch.Total.Completeness
import FrontierResearch.Fan.Trees
namespace FrontierResearch.Cube.Fan
noncomputable def basic (v : Nat → Term) : World where
  asks i a := ∃ j, i = 16*j+15 ∧ Requests (v j) a
  lower := by
    rintro i t ⟨j,rfl,_,_,_,rfl⟩
    rw [paint_tier]
    unfold level
    repeat first | omega | split
  unmarked := by
    rintro i t ⟨j,rfl,_⟩
    unfold level
    repeat first | omega | split
  job := jobs
  bounded _ _ := unpack_low _

theorem plain_node (v : Nat → Term) (j : Nat) :
    Profile (basic v) (node j) (v j) := by
  refine ⟨16*j+15,rfl,fun a => ?_⟩
  constructor
  · rintro ⟨i,h,t⟩
    have : i = j := by omega
    exact this ▸ t
  · exact fun t => ⟨j,rfl,t⟩

theorem single_tree_demo (t : Tree) (i : Nat) : FiniteSafe (t.code i) ↔ Strong t.term := by
  refine ⟨fun h => (finite_iff _).mp h (t.typed i (fun _ => .atom 0)),fun sn => ?_⟩
  obtain ⟨v,_,applyModel⟩ := assign_tree t i sn
  exact (applyModel (basic v) (plentiful rfl) (fun j _ _ => plain_node v j)).safe

#print axioms single_tree_demo
end FrontierResearch.Cube.Fan
open Lean
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  for root in [`FrontierResearch.Cube.Fan.single_tree_demo, `FrontierResearch.Cube.Tree.safe_iff, `FrontierResearch.Total.pi_two_complete, `FrontierResearch.Total.register_complete] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut mods : NameSet := {}
    let mut missing : Nat := 0
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.drop 1
      if seen.contains n then continue
      seen := seen.insert n
      if let some idx := env.getModuleIdxFor? n then
        let mod := env.header.moduleNames[idx.toNat]!
        if Name.isPrefixOf `FrontierResearch mod || Name.isPrefixOf `OneRedex mod then
          mods := mods.insert mod
      if let some inf := env.checked.get.find? n then
        todo := inf.getUsedConstantsAsSet.toList ++ todo
      else
        missing := missing + 1
    logInfo m!"{root} -- seen {seen.toList.length} missing {missing} repo modules {mods.toList.length} old proof {mods.contains `FrontierResearch.Cube.Safety}, uses old result {seen.contains `FrontierResearch.Cube.Tree.safe_iff}"
```

Both proofs passed. The direct theorem needs 19 local modules and the alternative needs 30. Keep the direct theorem, share the induction, and leave the comparison outside the production library. Separating the compiler from the examples first hid `Total.calls` through a transitive import. Importing that lemma directly in `Total.Hardness` repaired the build.
