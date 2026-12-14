import FrontierResearch.ShapeTest.Semantics
import FrontierResearch.Copy.Identity
/-! One safe ground equation has no solution in reducibility candidates. -/
namespace FrontierResearch.ShapeTest
open Marker Uniform

/-- The same fresh variable passes p and F, but G checks the extra guard. -/
theorem probe (h : readTy H w f) :
    Quiet (fresh w 0) (.app (rename Nat.succ f) (.var 0)) := by
  have x : Test 0 (fresh w 0) (.var 0) := .mark rfl
  have y : readTy F (fresh w 0) (.var 0) :=
    ⟨clean_arrow (clean_test x), by intro e; cases e⟩
  have one := h.1.1 (Map.shifted _ _) x
  have two := h.2.1 (Map.shifted _ _) y
  exact joint_quiet one (two.2 rfl)

/-- The probe may be replaced by any clean input in this same world. -/
theorem quiet_result (h : readTy H w f) (uok : Clean w u) : Quiet w (.app f u) := by
  have q := plug_quiet (probe h) uok
  have drop : subst (one u) (rename Nat.succ f) = f := by rw [subst_rename]; exact subst_var f
  rw [inst,subst,drop] at q
  exact q

theorem accepts (h : readTy H w f) : readTy V w f := by
  refine ⟨?_, by intro e; cases e⟩
  intro v r hr u hu
  exact (stable_read _).quiet (quiet_result ((stable_read H).ren hr h) ((stable_read D).clean hu))

theorem agrees : Agree H (.meet H V) := by
  refine ⟨rfl, ?_⟩
  funext w f
  exact propext ⟨fun h => ⟨h,accepts h⟩, And.left⟩

theorem safe : FiniteSafe exampleE := by
  apply safe_of_agree
  intro a z h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
  exact agrees

/-- Q004 fails even on a one-entry list. -/
theorem separation :
    exampleE.length = 1 ∧ FiniteSafe exampleE ∧ ¬ ∃ v, Models exampleE v :=
  ⟨rfl,safe,no_model⟩

theorem not_necessary :
    ¬ ∀ E : Theory, FiniteSafe E → ∃ v : Nat → Candidate, Models E v :=
  fun all => no_model (all exampleE safe)

/-- The premise H has an open inhabitant, and the new V projection can be used. -/
theorem open_call : Has exampleE (fun _ => H) (.app (.app (.var 0) d) d) b := by
  have v : Has exampleE (fun _ => H) (.var 0) V :=
    Guarded.useIncl (a := H) List.mem_cons_self (.var _ _)
  exact .app (.app v Copy.self_typing) Copy.self_typing

theorem not_typable : ¬ Typed exampleE call := by
  rintro ⟨_,_,h⟩
  exact call_diverges ((finite_iff _).mp safe h)

/-- The identity itself cannot satisfy the two tests at once in the typing system. -/
theorem identity_excluded : ¬ ∃ g, Has exampleE g ident H := by
  rintro ⟨g,h⟩
  have v : Has exampleE g ident V := Guarded.useIncl (a := H) List.mem_cons_self h
  exact not_typable ⟨g,b,.app (.app v Copy.self_typing) Copy.self_typing⟩

/-- Adding the single candidate-valid equality changes safety. -/
theorem union_unsafe :
    FiniteSafe exampleE ∧ FiniteSafe [idem] ∧ ¬ FiniteSafe ([idem] ++ exampleE) :=
  ⟨safe,idem_safe,augmented_unsafe⟩

end FrontierResearch.ShapeTest
