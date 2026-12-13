# Review of the exact degree of safety

13 December 2026 · [Issue 87](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/87) · [Original question](https://tlca.di.unito.it/opltlca/problem11.pdf) · [Proof snapshot](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/db4b1f16cdc3ac84caa68fb96f97f51f14ac7b27) · [Revised paper](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/9c56a59407e92cb1f369a6913bc13ca3cbc5d7f4/output/pdf/tlca11-safety.pdf#page=35)

**Result.** [Safety is Π⁰₂-complete](../research/claims/C026.md) for arbitrary finite lists of fixed equations. Use the [approved Curry-style D](../research/problem.md). The original sheet asks for a condition and leaves the base typing rules implicit. This complexity question is additional. The approved statement is byte-identical to the version at `d09225707a69228f25ed2ee030f093edce97fa4d`.

## What the theorem quantifies over

1. [Rules](../standalone/OneRedex/Rules.lean) uses list membership, the least congruence for both constructors, result conversion, and pairing on the same subject. `finite_iff` equates finite contexts covering the free indices with arbitrary total environments. [Terms](../standalone/OneRedex/Terms.lean) includes both application children and reduction under lambda. Strong normalization is accessibility for that full relation.
2. For a fixed primitive test b, [binary_test](../formal/FrontierResearch/Total/Simulation.lean) gives one closed M. Its first numeral is p, its second n. The search represents the pair of these numbers and iterates over k. Each unsuccessful round takes a positive number of reductions. A successful search gives strong normalization by reversing admissible head steps. This uses the [delayed recursive call](../formal/FrontierResearch/SNDiag/Search.lean).
3. [The numerical printer](../formal/FrontierResearch/Total/Encode.lean) only receives p. A finite tower of compositions in the **subject** supplies n. [Calls](../formal/FrontierResearch/Total/Calls.lean) types each tower and reduces it on zero to the corresponding call. Conversely [all_safe](../formal/FrontierResearch/Fan/Safety.lean) proves safety for every typable subject. The [substitution theorem](../formal/FrontierResearch/Fan/Sound.lean) works on one open term across varying contexts and results. It does not classify typable terms as towers.
4. [Numerical.upper](../formal/FrontierResearch/Numerical/Upper.lean) asks for evidence that e is a list code, even on an invalid proposed typing. For each passing proof under e it requires an ordinary typing of the identical subject. The [readback](../formal/FrontierResearch/Numerical/Read.lean) permits arbitrary auxiliary numbers. Context extension commutes with decoding. Exact syntax tags for subjects and lists keep junk out of the language. [C008](../research/claims/C008.md) independently uses a different certificate and a bound on all reduction paths.
5. [Total.pi_two_complete](../formal/FrontierResearch/Total/Completeness.lean) combines numerical membership and many-one hardness. [Total.reduction](../formal/FrontierResearch/Total/Hardness.lean) gives a valid list for every p, with no promise on input and no common witness bound.

## Definition and proof review

[Issue 93](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/93). An independent source reader checked the [initial lower bound](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/77694e1468bea1383c96a1ad0cce96d4d5885e74) against the original. The input order, single list, injectivity and proof for all typings passed that reading. The reader questioned the identification of the primitive formula with the usual hierarchy and suggested choosing a universal machine.

[Issue 95](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/95) addressed this by proving [register_iff](../formal/FrontierResearch/Total/Matrix.lean) for every predicate. Each computable relation can have its own two register programs, recognizing complementary answers on triples. Pair the existential input with an accepting run. In reverse, compile the primitive test and check its output for zero or positivity. This avoids needing one universal program in Lean. [The ordinary simulation argument](../sources/README.md#exact-degree-for-finite-lists) relates those machines to general algorithms. The formal result does not assert that every Lean function is computable.

**Second source audit.** A separate reader checked the combined proof at [7ece39f](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/7ece39f0f24658d5a9866ab7692dfab63787e6f5), with formal sources unchanged from db4b1f1. The reader found no remaining source gap in the arithmetic conventions, malformed inputs, fixed-list dependency, unrestricted typing proof, candidate recursion or audit imports. The computation comparison above remains an ordinary argument. In particular, f depends on b, and the list depends on p. Individual witnesses k may depend on both p and n.

The formal set convention is membership in a list. The extra Lean check below proves that two lists with the same members have identical safety. For a representation requiring unique codes, sort by the paired type codes and remove duplicates. Both operations are effective on finite lists. The inverse on canonical inputs just reads that list. Validity and canonical order are decidable by parsing the finite code and comparing with its sorted, deduplicated copy. This last recoding is an ordinary observation. Neither theorem in Lean requires it.

## Reconstruction before reading Lean

[Issue 94](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/94). The first reader started from the source sheet and the manuscript alone. They recovered the unsafe direction and the numerical argument. They withheld agreement on the all-typings direction of the [first paper](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/18266a9edbc5eddaeb81d18e4c3294f62ac939ae/output/pdf/tlca11-safety.pdf#page=37). Their objections and the changes in the 43-page revision are recorded here. The following three bullets use that revision’s page numbers.

- **Meaning of a slot, finite selections and descent.** Pages 39–40 now define Pick and View in arbitrary columns, give the exact candidate of a slot and prove strict descent. The finite-prefix restriction is part of View. A depth d witness takes at most 2 to the power d values. One request per distinct selected arrow suffices. No bound applies to all requests together. Page 40 proves restoration under a common prefix and explains why this restricted test suffices for substitution.
- **Six composition letters and variance.** Page 41 lists both triples and proves both changes on a whole cylinder, including the outside tests. It reverses the changes at the two arrow inputs. It combines the finitely many cylinders before collecting the countably many requests.
- **Arbitrary subjects and the two apparent syntactic assumptions.** Page 42 gives the simultaneous substitution argument with the premises for open terms, conversion, binders, erasure and duplication. Weakening to o is a semantic inclusion only. The translated successor application is literally the next numeral by definition. No expansion rule for the equated system enters that step.

Two more readers worked from the original and [the 43-page revision](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/7ece39f0f24658d5a9866ab7692dfab63787e6f5/output/pdf/tlca11-safety.pdf#page=39) without opening Lean. Both still found the rank, restoration and simultaneous substitution arguments too compressed to certify from the paper alone. One identified the step from separate constant refinements to one varying request column as the smallest gap. That reader also asked for explicit use of the nth and next requests and independent checks of the compiler and arithmetic.

The [expanded proof](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/9c56a59407e92cb1f369a6913bc13ca3cbc5d7f4/output/pdf/tlca11-safety.pdf#page=39) retains the four-page main argument. Page 39 now gives the valuation by indices and both measures on both constructors. Page 40 proves candidate closure before any typing argument. Page 41 quantifies over all surroundings and prefixes and gives the intermediate columns F(j) with disjoint changes. The example uses different requests on bits 0 and 1. Pages 42–43 spell out scheduling and every quantifier in the three inclusions. Pages 43–44 prove the join for two arbitrary targets and the binder step with renaming, substitution and separate induction on the two reductions. The [register compiler](../formal/FrontierResearch/Counter/BlocksExit.lean#L77), [search proof](../formal/FrontierResearch/Total/Simulation.lean) and [arithmetic checker](../formal/FrontierResearch/Numerical/Horn.lean) have Lean proofs of their specifications. The standard tape simulation is still an ordinary argument.

**Recheck of the 45-page proof.** On [207646b](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/207646beba1c33dbbc2b6ffc6642ce6fd3980e77/output/pdf/tlca11-safety.pdf#page=39) the returning reader accepted the revised rank, restoration, specialization, substitution and checker arguments. They initially thought active marks needed ordinary requests for all scheduled types. This would invalidate the synchronization argument. For a mark a* one takes Pick(a*,a*) by zero projections. The second Pick in View has the scheduled type J(d,j) as its source. The reader checked that distinction and withdrew the objection. The final text makes both steps explicit on pages 39 and 42.

## Attempts and controls

- Running through all n in one term could diverge even if every individual search terminates. The [outline](../notes/2026-12-13-totality.md) instead supplies each n by a finite subject. A common finite height for all requests fails because ordinary arrow heights are unbounded. [View.down](../formal/FrontierResearch/Fan/Rank.lean) compares the maximum lexicographic pair over the finite set of rows' values.
- [Total.examples and unbounded](../formal/FrontierResearch/Total/Examples.lean) use the same M throughout. At p = 0 the only witness is k = n. At p = 1 only input 0 fails. At p = 3 only input 2 fails. [Total.controls](../formal/FrontierResearch/Total/Calls.lean) checks zero and one shift.
- The first stack design compared the whole goal stack with the proposed conclusion. On a singleton stack the code of the stack already exceeds its head. The [first checked version](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/3ed3b7c151e2ccf58a2865355a82001c74e8126e/formal/FrontierResearch/Numerical/Horn.lean) fixed the comparison but stopped before proving exactness with typed continuations. The [final checker](../formal/FrontierResearch/Numerical/Horn.lean) consumes instructions directly. It checks the full clause with the current head, proves soundness backwards on pending goals and completeness by a prefix independent of the continuation. Its controls include two commands, zero ticks and an impossible claim for all certificates.
- [Numerical.examples](../formal/FrontierResearch/Numerical/Controls.lean) covers the empty list, malformed code 1, an actual typed self-loop, its rejection without equations, and all free-variable indices. The extra checks below put that loop in a discarded argument.

## Reproduction

- At [the proof commit](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/commit/db4b1f16cdc3ac84caa68fb96f97f51f14ac7b27), `python3.12 scripts/reproduce.py --formal --output <fresh-directory>` cloned clean sources. [Receipt](../results/complexity-check.json) with Python 3.12.5 and Lean 4.33.1. All 35 tests, infrastructure, formal and gate passed. The [321 named reports](../formal/audit.json) matched exactly and `leanchecker --fresh AxiomAudit` passed. No numerical experiments were registered. Their status is NOT_RUN, hence the separate INFRASTRUCTURE_ONLY summary label.
- `./standalone/check-reduction.sh` rebuilt 134 modules from source outside Lake, treating warnings as errors. All 262 exact axiom reports passed and so did `leanchecker --fresh ReductionAudit`. The three top-level results `member`, `pi_two_complete` and `register_complete` use exactly `propext`, `Classical.choice` and `Quot.sound`. No additional axioms or admissions.
- [Rebuild instructions](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/9c56a59407e92cb1f369a6913bc13ca3cbc5d7f4/paper/README.md). The checked PDF has 45 pages and SHA-256 `06fc3fabd6e340e8c173b592e273d8bcebb409f88eb3dc6dc6559aea4bd0220e`. Its 358 local source annotations resolve to declarations at the pinned proof commit. The 11 external targets returned HTTP 200. The paper was rendered and the new pages checked visually. The final integration and CI readback are recorded on [issue 87](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/87).

## Extra checks for the review

An always-accepting one-edge machine gives a safe list for every parameter. That list cannot type the term (λx.I) Ω. The same term does have a numerical typing proof under the bad equation, and none without equations. A malformed application with no child pair fails for all certificates and all finite lists.

The set-invariance check uses only `propext`. The three term and code checks use exactly the same three standard axioms as the main result. These four supplementary reports are outside both inventory counts. From the repository root run

```sh
cd formal
lake build FrontierResearch.Total.Completeness
sed -n '/^```lean$/,/^```$/p' ../reviews/2026-12-13-complexity.md | sed '1d;$d' | lake env lean -DwarningAsError=true --stdin
```

```lean
import FrontierResearch.Total.Completeness
namespace FrontierResearch.CrossCheck
open Counter Counter.Coding Numerical

def hidden : Term := .app (.lam (.lam (.var 0))) omegaTerm

theorem hidden_fails (s : FiniteSafe E) : ¬ Typed E hidden := by
  rintro ⟨_,_,h⟩
  exact not_strong_omega (Marker.sn_arg ((finite_iff E).mp s h))

theorem always :
    ∃ m, width m = 0 ∧ ∀ p, FiniteSafe (Total.instanceOf m p) ∧
      ¬ Typed (Total.instanceOf m p) hidden := by
  obtain ⟨m,hm,h⟩ := Total.binary [(1,.inc,0,0)]
  refine ⟨m,hm,fun p => ?_⟩
  have s := (Total.instance_iff hm p).mpr (fun n =>
    (h p n).mpr (.step (List.mem_singleton.mpr rfl) trivial .done))
  exact ⟨s,hidden_fails s⟩

theorem contrast : Proved operation (theory bad) (subject (tm hidden)) ∧
    ¬ Proved operation 0 (subject (tm hidden)) := by
  let g : Ctx := fun _ => .atom 0
  have use : Has bad g (.lam (.lam (.var 0)))
      (.arr (.atom 0) (.arr (.atom 0) (.atom 0))) := .lam (.lam (.var _ 0))
  refine ⟨print_subject (E := bad) (m := hidden) ⟨g,_,.app use (omega_typable g)⟩,?_⟩
  intro p
  obtain ⟨t,e,h⟩ := (subject_iff [] _).mp p
  rw [← tm_inj _ _ e] at h
  exact hidden_fails ((finite_iff []).mpr empty_safe) h

theorem invalid (E : Theory) (w : Nat) :
    check operation (theory E) (subject (link 2 0)) w ≠ 0 := by
  intro h
  obtain ⟨t,ht,_⟩ := (subject_iff E _).mp (verified h)
  cases t <;> simp [tm,varCode,lamCode,appCode,link_eq] at ht
  exact Nat.succ_ne_zero _ ht.symm

theorem transport {E F : Theory} (inc : E ⊆ F) (h : Equal E a b) : Equal F a b := by
  induction h with
  | given mem => exact .given (inc mem)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact l.trans r
  | arr _ _ l r => exact .arr l r
  | meet _ _ l r => exact .meet l r

theorem restrictSafety {E F : Theory} (inc : E ⊆ F) (h : FiniteSafe F) : FiniteSafe E := by
  intro xs m a w t
  apply h xs m a w
  generalize lookup xs = g at t ⊢
  clear w
  induction t with
  | var => exact .var _ _
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r
  | pair _ _ l r => exact .pair l r
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | conv _ e ih => exact .conv ih (transport inc e)

theorem sameSet {E F : Theory} (eq : ∀ t, t ∈ E ↔ t ∈ F) : FiniteSafe E ↔ FiniteSafe F :=
  ⟨restrictSafety (fun {_} h => (eq _).mpr h),restrictSafety (fun {_} h => (eq _).mp h)⟩

#print axioms sameSet
#print axioms always
#print axioms contrast
#print axioms invalid
end FrontierResearch.CrossCheck
```

These reviews and checks were AI-assisted. They do not establish priority, external peer review or acceptance by the problem list. The construction uses many equations. [Unsafe singleton recognition](../research/questions/Q021.md) is still open.
