import FrontierResearch.OneEquation.Tree
import FrontierResearch.Cube.Controls

namespace FrontierResearch.OneEquation
open Cube Tree

theorem empty : FiniteSafe [pack []] :=
  safe ((finite_iff _).mpr fun _ _ _ h => empty_safe h)

/-- Two overlapping source types, with distinct labels at the outputs.
No disjointness of the selectors is needed for either projection. -/
theorem overlap (x y z : Ty) :
    let E : Theory := [(x,y),(x,z)]
    Moves [pack E] (x,y) ∧ Moves [pack E] (x,z) :=
  ⟨select List.mem_cons_self, select (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem repeated (i : Nat) : FiniteSafe [pack ((app S S).code i)] := by
  let o := Ty.atom 0
  have h := Has.app (simpleS (E := []) (g := defaultCtx))
    (simpleS (a := o) (b := o) (c := o))
  exact (strong_iff _ i).mpr (empty_safe h)

/-- The last argument may be erased. It can also run forever. -/
def erased : Tree := app (app K K) diverging

theorem discarded (i : Nat) :
    Steps erased.term kTerm ∧ ¬ FiniteSafe [pack (erased.code i)] := by
  constructor
  · exact .cons (.left (.beta _ _)) (.cons (.beta _ _) (.refl _))
  · intro ok
    have sn := (strong_iff erased i).mp ok
    have e : Steps erased.term (.app (.app kTerm kTerm) omegaTerm) :=
      (Steps.refl _).under_app (D_path.under_app D_path)
    exact (strong_of_steps e sn).no_loop (.right loop)

theorem controls (i : Nat) :
    (nested.code i).length = 13 ∧ FiniteSafe [pack (nested.code i)] ∧
    (diverging.code i).length = 27 ∧ ¬ FiniteSafe [pack (diverging.code i)] :=
  ⟨rfl, safe (nested_safe i), rfl, fun h => diverging_unsafe i ((tree_iff _ _).mp h)⟩

end FrontierResearch.OneEquation
