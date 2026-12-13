import FrontierResearch.Total.Examples
import FrontierResearch.Total.Matrix
import FrontierResearch.Numerical.Controls

namespace FrontierResearch.Total
open Counter Numerical

/-- A primitive recursive test for the exact list language, including its
behaviour off the range of the list encoder. -/
theorem member : PiTwo language :=
  ⟨matrix (check operation), primitive (check_prim certified), upper (exact_check operation)⟩

/-- Many-one completeness with a primitive recursive map for each input
predicate. The stronger output guarantee is given by `reduction`. -/
theorem pi_two_complete : PiTwo language ∧
    (∀ A : Nat → Prop, PiTwo A → ∃ f, Prim f ∧ ∀ p, A p ↔ language (f (input p))) :=
  ⟨member,hard⟩

/-- The same result using decidable ternary relations in the register
model. Each reduction is still certified primitive recursive. -/
theorem register_complete : RegisterTwo language ∧
    (∀ A : Nat → Prop, RegisterTwo A → ∃ f, Prim f ∧ ∀ p, A p ↔ language (f (input p))) :=
  ⟨(register_iff _).mpr member,fun A h => hard A ((register_iff _).mp h)⟩

end FrontierResearch.Total
