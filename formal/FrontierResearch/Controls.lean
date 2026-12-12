import FrontierResearch.Rules

namespace FrontierResearch

def d : Term := .lam (.app (.var 0) (.var 0))
def omegaTerm : Term := .app d d

theorem loop : Step omegaTerm omegaTerm :=
  .beta (.app (.var 0) (.var 0)) d

theorem not_strong_omega : ¬ Strong omegaTerm := by
  have noLoop : ∀ m, Strong m → Step m m → False := by
    intro m h
    induction h with
    | intro _ _ ih => exact fun s => ih _ s s
  exact fun h => noLoop _ h loop

def bad : Theory := [(.atom 0, .arr (.atom 0) (.atom 0))]

theorem omega_typable (g : Ctx) : Has bad g omegaTerm (.atom 0) := by
  have eq : Equal bad (.atom 0) (.arr (.atom 0) (.atom 0)) := .given (by simp [bad])
  have x : Has bad (push (.atom 0) g) (.var 0) (.atom 0) := .var _ _
  have t : Has bad g d (.arr (.atom 0) (.atom 0)) := .lam (.app (.conv x eq) x)
  exact .app t (.conv t eq.symm)

theorem bad_unsafe : ¬ Safe bad :=
  fun h => not_strong_omega (h (omega_typable (fun _ => .atom 0)))

end FrontierResearch
