import FrontierResearch.Cube.Controls

namespace FrontierResearch.Bracket
open Cube

inductive Expr where
  | var (n : Nat)
  | S | K
  | app (f x : Expr)
  deriving DecidableEq, Repr

def Expr.term : Expr → Term
  | .var i => .var i
  | .S => sTerm
  | .K => kTerm
  | .app f u => .app f.term u.term

def Expr.bind : Expr → Expr
  | .var 0 => .app (.app .S .K) .K
  | .var (i+1) => .app .K (.var i)
  | .S => .app .K .S
  | .K => .app .K .K
  | .app f u => .app (.app .S f.bind) u.bind

def compile : Term → Expr
  | .var i => .var i
  | .app f u => .app (compile f) (compile u)
  | .lam b => (compile b).bind

def Expr.tree : Expr → Tree
  | .var _ | .K => .K
  | .S => .S
  | .app f u => .app f.tree u.tree

def translate (m : Term) := (compile m).tree

theorem bind_width (e : Expr) : width e.bind.term = width e.term - 1 := by
  induction e with
  | var i => cases i <;> simp [Expr.bind,Expr.term,width,sTerm,kTerm]
  | S | K => rfl
  | app f u l r =>
    simp only [Expr.bind,Expr.term,width,l,r]
    have e : width sTerm = 0 := rfl
    omega

theorem compile_width (m : Term) : width (compile m).term = width m := by
  induction m with
  | var => rfl
  | app _ _ l r => simp only [compile,Expr.term,width,l,r]
  | lam _ ih => simp only [compile,bind_width,ih,width]

theorem exact_tree (e : Expr) (h : width e.term = 0) : e.tree.term = e.term := by
  induction e with
  | S | K => rfl
  | var i => cases h
  | app f u l r =>
    change max (width f.term) (width u.term) = 0 at h
    exact congr (congrArg Term.app (l (by omega))) (r (by omega))

theorem closed (h : width m = 0) : (translate m).term = (compile m).term :=
  exact_tree _ ((compile_width m).trans h)

end FrontierResearch.Bracket
