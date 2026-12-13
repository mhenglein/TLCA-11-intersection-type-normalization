import FrontierResearch.SNDiag.Primitive

namespace FrontierResearch.SNDiag
open Marker

def yes : Term := .lam (.lam (.var 1))
def reset : Term := .lam zero

theorem yes_sn : Strong yes := lam_strong (lam_strong (variable_inert 1).strong)

def Pick (i : Nat) (m : Term) := Path m (if i = 0 then yes else zero)

theorem pick_stable (i) : Stable (Pick i) where
  sn _ h := stableSN.restore h (by split; exact yes_sn; exact zero_ok.sn)
  back _ _ h p := Path.cons h p

def choose (m : Term) := Term.app (.app m reset) yes

theorem pick (hn : NatAt n m) : Pick n (choose m) := by
  apply hn Pick pick_stable _ (lam_strong zero_ok.sn) _ _ Path.refl
  intro i u h
  exact .cons (call Term.var zero ((pick_stable _).sn h)) .refl

theorem choose_path (hn : NatAt n m) (x : Strong u) (y : Strong v) :
    Path (.app (.app (choose m) u) v) (if n = 0 then u else v) := by
  apply (((pick hn : Path _ _).left u).left v).trans
  split
  · exact .cons ((call Term.var (.lam (.var 1)) x).left v)
      (.cons (call (snoc u Term.var) (.var 1) y) .refl)
  · exact .cons ((call Term.var (.lam (.var 0)) x).left v)
      (.cons (call (snoc u Term.var) (.var 0) y) .refl)

end FrontierResearch.SNDiag
