import FrontierResearch.SNDiag.Numeral

namespace FrontierResearch.SNDiag
open Marker

/-- A loop stores its index and accumulator together. -/
def PairAt (i a : Nat) (p : Term) :=
  ∀ P, Stable P → ∀ h, Strong h →
    (∀ u v, NatAt i u → NatAt a v → P (.app (.app h u) v)) → P (.app p h)

def pack : Term := .lam (.lam (.lam (.app (.app (.var 0) (.var 2)) (.var 1))))
def pair (x y : Term) := Term.app (.app pack x) y

theorem pair_ok (x : NatAt i u) (y : NatAt a v) : PairAt i a (pair u v) := by
  intro P ok h sh r
  let b := Term.app (.app (.var 0) (.var 2)) (.var 1)
  apply ok.back (((call Term.var (.lam (.lam b)) x.sn).left v).left h)
  apply ok.back ((call (snoc u Term.var) (.lam b) y.sn).left h)
  apply ok.back (call (snoc v (snoc u Term.var)) b sh)
  exact r u v x y

theorem take_second (p : PairAt i a m) : NatAt a (.app m zero) := by
  apply p _ (nat_stable a) _ zero_ok.sn
  intro u v x y
  apply (nat_stable _).back ((call Term.var (.lam (.var 0)) x.sn).left v)
  exact (nat_stable _).back (call (snoc u Term.var) (.var 0) y.sn) y

theorem pair_stable (i a) : Stable (PairAt i a) where
  sn _ h := sn_fun (take_second h).sn
  back _ _ e h P ok f k t := ok.back (e.left f) (h P ok f k t)

end FrontierResearch.SNDiag
