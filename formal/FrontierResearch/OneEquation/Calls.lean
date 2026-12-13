import FrontierResearch.OneEquation.Tree
import FrontierResearch.Total.Calls

namespace FrontierResearch.OneEquation
open Cube Total Bracket SNDiag

/-- The entire tower uses one packed equation. Even its unused subterms
are covered by the implication from the old safety theorem. -/
theorem tower_reaches (t : Tree) (n : Nat) :
    Reaches (rules t) (.app (tower n t.term) z.term) (.atom 0) := by
  have start : Reaches (rules t) t.term (node im) := by
    apply tree t im
    intro e h
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))))
  have zeroTree : Reaches (rules t) z.term (node 1) := by
    apply tree z 1
    intro e h
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))
  have nextTree : Reaches (rules t) u.term (node iu) := by
    apply tree u iu
    intro e h
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))))
  have step := (direct comp_typed).use (comp_mem t)
  have build (k : Nat) (f : Term) (h : Reaches (rules t) f (node 0)) :
      Reaches (rules t) (tower k f) (node 0) := by
    induction k generalizing f with
    | zero => exact h
    | succ k ih => exact ih _ ((step.apply nextTree).apply h)
  exact ((build n _ (start.use (root_mem t))).use (fun_mem t)).apply zeroTree

theorem all_calls (t : Tree) (h : FiniteSafe [pack (rules t)]) (n : Nat) :
    Strong (.app t.term (translate (num n)).term) := by
  have path := iter_steps n t.term z.term
  rw [iter_eq_num] at path
  exact strong_of_steps path ((tower_reaches t n).strong h)

end FrontierResearch.OneEquation
