import FrontierResearch.Cube.Safety
import OneRedex.Guard
import OneRedex.Controls

namespace FrontierResearch.Cube
open Tree

def I : Tree := app (app S K) K
def D : Tree := app (app S I) I
def nested : Tree := app I (app I K)
def diverging : Tree := app D D

theorem simpleS : Has E g sTerm (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) := by
  let k := push a (push (.arr a b) (push (.arr a (.arr b c)) g))
  have f : Has E k (.var 2) (.arr a (.arr b c)) := .var _ _
  have h : Has E k (.var 1) (.arr a b) := .var _ _
  have x : Has E k (.var 0) a := .var _ _
  exact .lam (.lam (.lam (.app (.app f x) (.app h x))))

theorem I_has : Has E g I.term (.arr a a) :=
  .app (.app (simpleS (b := .arr a a)) k_typing) k_typing

theorem nested_safe (i) : FiniteSafe (nested.code i) := by
  apply (nested.safe_iff i).mpr
  have p : Has [] (fun _ => .atom 0) nested.term (kTy (.atom 0) (.atom 0)) :=
    .app I_has (.app I_has k_typing)
  exact empty_safe p

theorem I_path : Steps I.term ident :=
  .cons (.left (.beta _ _)) (.cons (.beta _ _)
    (.cons (.lam (.left (.beta _ _))) (.cons (.lam (.beta _ _)) (.refl _))))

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
