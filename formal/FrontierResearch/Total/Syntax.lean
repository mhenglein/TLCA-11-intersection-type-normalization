import FrontierResearch.Bracket.Language
import FrontierResearch.SNDiag.Numeral

/-! A single finite theory for a fixed S,K computation and all numeral inputs.

The offsets are deliberately explicit.  The zero tree starts at one, the
successor tree starts after it, and the source tree starts after both. -/
namespace FrontierResearch.Total
open Cube Bracket SNDiag

def z : Tree := translate zero
def u : Tree := translate next

def iu : Nat := 1 + z.count
def im : Nat := iu + u.count

def compCase (b : Bool) : Ty :=
  Ty.arr (.arr (mark 0 b) (mark 1 b))
    (.arr (.arr (mark 1 b) (mark 2 b))
      (.arr (mark 0 b) (mark 2 b)))

def comp : Ty := copies compCase

/-- These three equations are independent of the printed tree. -/
def header : Theory :=
  [ includeTy (node im) (node 0)
  , includeTy comp (.arr (node iu) (.arr (node 0) (node 0)))
  , includeTy (node 0) (.arr (node 1) (.atom 0)) ]

def rules (t : Tree) : Theory :=
  header ++ (z.code 1 ++ (u.code iu ++ t.code im))

@[simp] theorem iu_eq : iu = 1 + z.count := rfl
@[simp] theorem im_eq : im = 1 + z.count + u.count := rfl

end FrontierResearch.Total
