import OneRedex.Guard
import OneRedex.Optimal
import OneRedex.Controls

/-! Sharp bound and controls. Importing this file needs no type tables,
candidate interpretations, ordinary completeness or external libraries. -/
namespace FrontierResearch

/-- Every counterexample yields a call with minimum normalizing length three. -/
theorem sharp_probe (t : Typed E m) (diverges : ¬ Strong m) :
    width (probeFn m) = 0 ∧ Normal (probeFn m) ∧
    Has E defaultCtx (.app (probeFn m) ident) target ∧
    ThreeToId (.app (probeFn m) ident) ∧ ¬ WithinTwo (.app (probeFn m) ident) ∧
    ¬ Strong (.app (probeFn m) ident) := by
  obtain ⟨w,n,adm,short,reflect⟩ := make_probe t
  have fail := fun h => diverges (reflect h)
  exact ⟨w,n,adm.call,short,fun h => fail (two_steps_force_strong n h),fail⟩

theorem finite_three_iff (E : Theory) : FiniteSafe E ↔
    ∀ f, width f = 0 → Normal f → Has E defaultCtx (.app f ident) target →
      ThreeToId (.app f ident) → Strong (.app f ident) :=
  (finite_iff E).trans (three_iff E)

theorem sharp_example :
    ∃ f, width f = 0 ∧ Normal f ∧ Has bad defaultCtx (.app f ident) target ∧
      ThreeToId (.app f ident) ∧ ¬ WithinTwo (.app f ident) ∧ ¬ Strong (.app f ident) :=
  ⟨_, sharp_probe (E := bad) (m := omegaTerm)
    ⟨_,_,omega_typable defaultCtx⟩ not_strong_omega⟩

theorem normal_d : Normal d := by
  intro _ s
  cases s with
  | lam a => cases a with
    | left z | right z => cases z

/-- (λx.x x) I → I I → I really uses the two-step case of the lower bound. -/
theorem two_example : WithinTwo (.app d ident) ∧ Strong (.app d ident) := by
  have h : WithinTwo (.app d ident) :=
    .inr ⟨.app ident ident,.beta _ _,.inr ⟨ident,.beta _ _,normal_ident⟩⟩
  exact ⟨h,two_steps_force_strong normal_d h⟩

end FrontierResearch
