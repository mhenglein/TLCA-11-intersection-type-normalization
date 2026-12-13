import FrontierResearch.Loops.Check

namespace FrontierResearch.Loops
open Effective

def cycle : Certificate := ⟨omegaPacket,[],omegaTerm,omegaTerm,[],omegaTerm,[]⟩

def noEdge : Certificate :=
  ⟨⟨[],ident,.arr o o,.lam .var⟩,[],ident,ident,[],ident,[]⟩

/-- D D → h (D D), using just the singleton equation. -/
def growth : Certificate :=
  let a := Guarded.A
  let q := Guarded.q
  let t := Ty.arr a Guarded.r
  let xx := Derivation.app Guarded.X (.right Guarded.X .var) (.left (.arr Guarded.X q) .var)
  let d := Derivation.lam (.app q .var xx)
  let useA := Derivation.right t (.conv t d .given)
  let proof := Derivation.app Guarded.X (.right Guarded.X useA) (.left (.arr Guarded.X q) useA)
  let n := Term.app (.var 0) Guarded.start
  ⟨⟨[.arr q Guarded.r],Guarded.start,q,proof⟩,[],Guarded.start,n,[],n,[]⟩

/-- (λx.λy.x x z) applied to itself. Crossing the new binder shifts z. -/
def below : Certificate :=
  let a := Term.lam (.lam (.app (.app (.var 1) (.var 1)) (.var 2)))
  let m := Term.app a a
  let n := inst (.lam (.app (.app (.var 1) (.var 1)) (.var 2))) a
  let xx := Derivation.app o (.conv o .var .given) .var
  let inner := Derivation.lam (.app o (.conv o xx .given) .var)
  let outer := Derivation.lam (.conv (.arr o o) inner (.symm .given))
  let proof := Derivation.app o outer (.conv (.arr o o) outer (.symm .given))
  ⟨⟨[o],m,o,proof⟩,[],m,n,[],n,[.var 1]⟩

theorem controls :
    check bad cycle = true ∧ check [] cycle = false ∧
    valid [] noEdge.packet = true ∧ check [] noEdge = false ∧
    check Guarded.single growth = true ∧ check [] growth = false ∧
    check bad below = true ∧ check bad {below with images := []} = false ∧
    check bad {below with stem := [ident]} = false ∧
    check bad {below with tail := [ident]} = false := by
  decide

end FrontierResearch.Loops
