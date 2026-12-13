import FrontierResearch.Cube.Tree
import OneRedex.Guard

namespace FrontierResearch.Cube
open Tree

def I : Tree := app (app S K) K

theorem simpleS : Has E g sTerm (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) := by
  let k := push a (push (.arr a b) (push (.arr a (.arr b c)) g))
  have f : Has E k (.var 2) (.arr a (.arr b c)) := .var _ _
  have h : Has E k (.var 1) (.arr a b) := .var _ _
  have x : Has E k (.var 0) a := .var _ _
  exact .lam (.lam (.lam (.app (.app f x) (.app h x))))

theorem I_has : Has E g I.term (.arr a a) :=
  .app (.app (simpleS (b := .arr a a)) k_typing) k_typing

theorem I_path : Steps I.term ident :=
  .cons (.left (.beta _ _)) (.cons (.beta _ _)
    (.cons (.lam (.left (.beta _ _))) (.cons (.lam (.beta _ _)) (.refl _))))

end FrontierResearch.Cube
