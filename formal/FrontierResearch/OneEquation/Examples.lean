import FrontierResearch.OneEquation.Controls
import FrontierResearch.OneEquation.Degree
import FrontierResearch.Numerical.Controls
import FrontierResearch.Total.Examples

namespace FrontierResearch.OneEquation
open Total SNDiag Counter.Coding

/-- A valid singleton, zero, a malformed code that passes the tail test,
and a two-entry list. The last has the same judgments as its singleton. -/
theorem syntax_controls :
    language (theory [pack []]) ∧ ¬ language 0 ∧
    shape 1 = 0 ∧ ¬ language 1 ∧
    ¬ language (theory [pack [], pack []]) := by
  refine ⟨(on_list _).mpr ⟨rfl, empty⟩, ?_, rfl, ?_, ?_⟩
  · intro h
    exact Nat.zero_ne_one ((on_list []).mp h).1
  · rintro ⟨E,e,_⟩
    exact Numerical.no_list_one ⟨E,e.symm⟩
  · intro h
    have len := ((on_list _).mp h).1
    simp at len

/-- The second parameter below fails at one input only, n = 2.
The safe parameter has no uniform bound on the least witness. -/
theorem trial_controls :
    ∃ m, width m = 0 ∧ FiniteSafe [pack (instanceOf m 0)] ∧
      ¬ FiniteSafe [pack (instanceOf m 3)] ∧
      ∀ n, Strong (.app (.app m (num 3)) (num n)) ↔ n ≠ 2 := by
  obtain ⟨m,h,ok,_,bad,test⟩ := Total.examples
  refine ⟨m,h,safe ok,fun e => bad ((rules_iff _).mp e),fun n => ?_⟩
  rw [test]
  omega

end FrontierResearch.OneEquation
