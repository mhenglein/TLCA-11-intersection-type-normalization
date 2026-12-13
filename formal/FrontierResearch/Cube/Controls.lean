import FrontierResearch.Cube.Safety
import FrontierResearch.Cube.Identity
import OneRedex.Controls

namespace FrontierResearch.Cube
open Tree

def D : Tree := app (app S I) I
def nested : Tree := app I (app I K)
def diverging : Tree := app D D

theorem nested_safe (i) : FiniteSafe (nested.code i) := by
  apply (nested.safe_iff i).mpr
  have p : Has [] (fun _ => .atom 0) nested.term (kTy (.atom 0) (.atom 0)) :=
    .app I_has (.app I_has k_typing)
  exact empty_safe p

theorem D_path : Steps D.term d := by
  have e : Steps D.term (.app (.app sTerm ident) ident) :=
    ((Steps.refl _).under_app I_path).under_app I_path
  exact e.trans (.cons (.left (.beta _ _)) (.cons (.beta _ _)
    (.cons (.lam (.left (.beta _ _))) (.cons (.lam (.right (.beta _ _))) (.refl _)))))

theorem diverging_unsafe (i) : ¬ FiniteSafe (diverging.code i) :=
  fun safe => not_strong_omega (strong_of_steps (D_path.under_app D_path)
    ((diverging.safe_iff i).mp safe))

theorem controls (i) :
    (nested.code i).length = 13 ∧
    Has (nested.code i) defaultCtx nested.term (node i) ∧ FiniteSafe (nested.code i) ∧
    (diverging.code i).length = 27 ∧
    Has (diverging.code i) defaultCtx diverging.term (node i) ∧ ¬ FiniteSafe (diverging.code i) :=
  ⟨rfl,nested.typed i _,nested_safe i,rfl,diverging.typed i _,diverging_unsafe i⟩

end FrontierResearch.Cube
