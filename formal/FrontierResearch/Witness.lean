import FrontierResearch.Identity
import FrontierResearch.Balanced
import FrontierResearch.Signed

namespace FrontierResearch

/-- A concrete failing theory exercises the full test, including the
fixed-output and three-step restrictions. -/
theorem balanced_failure :
    ∃ f, width f = 0 ∧ Normal f ∧ Basis 0 .full (profile f) ∧
      Marked (profile f) balanced ∧ ¬ AcceptsUnit (profile f) [] ∧
      Has balanced defaultCtx (.app f ident) target ∧
      ThreeToId (.app f ident) ∧ ¬ Strong (.app f ident) := by
  obtain ⟨f,w,nf,mark,short,reflect⟩ := make_probe
    (m := omegaTerm) (E := balanced) ⟨_,_,balanced_typing defaultCtx⟩
  have fail : ¬ Strong (.app f ident) := fun s => not_strong_omega (reflect s)
  refine ⟨f,w,nf,(basis_of_normal f (Nat.le_of_eq w) nf).1,mark,?_,?_,short,fail⟩
  · intro passes
    exact fail ((ordinary_iff _).mp ((accepts_iff w []).mp passes))
  · obtain ⟨d,hd,tf⟩ := mark
    exact .app tf (hd.identity _ _)

/-- The normal table test is nonvacuous even for safe theories. -/
theorem marked_safe_control (E : Theory) :
    ∃ X, Basis 0 .full X ∧ Marked X E ∧ AcceptsUnit X [] := by
  let ix := Ty.arr target target
  let f := Term.lam ident
  have normal : Normal f := by
    intro _ st
    unfold f ident at st
    cases st with
    | lam s => cases s with
      | lam t => cases t
  refine ⟨profile f,(basis_of_normal f (k := 0) (by decide) normal).1,?_,?_⟩
  · exact ⟨ix,.unit _ _,.lam (.lam (.var _ _))⟩
  · apply (accepts_iff (m := f) (by decide) []).mpr
    exact ⟨defaultCtx,target,.app (a := target) (.lam (.lam (.var _ _))) (.lam (.var _ _))⟩

theorem printed_passes : RestrictedTest printed :=
  (restricted_iff printed).mp printed_safe

end FrontierResearch
