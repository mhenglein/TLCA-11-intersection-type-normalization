import FrontierResearch.SNDiag.Head

namespace FrontierResearch.SNDiag
open Marker

def zero : Term := .lam (.lam (.var 0))
def next : Term := .lam (.lam (.lam
  (.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0)))))

def num : Nat → Term
  | 0 => zero
  | k+1 => .app next (num k)

theorem num_closed (n : Nat) : width (num n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num,width,ih]; rfl

@[simp] theorem sub_num (s : Nat → Term) (n : Nat) : subst s (num n) = num n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num,subst,ih]; rfl

/-- Church iteration. Its invariant can depend on the current index. -/
def NatAt (n : Nat) (m : Term) :=
  ∀ (P : Nat → Term → Prop), (∀ i, Stable (P i)) →
  ∀ f, Strong f → (∀ i u, P i u → P (i+1) (.app f u)) →
  ∀ z, P 0 z → P n (.app (.app m f) z)

theorem NatAt.sn (h : NatAt n m) : Strong m := by
  have v := variable_inert 0
  have k := h (fun _ => Strong) (fun _ => stableSN) _ v.strong
    (fun _ _ e => (v.apply e).strong) _ v.strong
  exact sn_fun (sn_fun k)

theorem nat_stable (n) : Stable (NatAt n) where
  sn _ h := h.sn
  back _ _ e h P ok f hf step z base :=
    (ok _).back ((e.left f).left z) (h P ok f hf step z base)

theorem zero_ok : NatAt 0 zero := by
  intro P ok f hf step z base
  apply (ok 0).back ((call Term.var (.lam (.var 0)) hf).left z)
  exact (ok 0).back (call (snoc f Term.var) (.var 0) ((ok 0).sn base)) base

theorem NatAt.succ (h : NatAt n m) : NatAt (n+1) (.app next m) := by
  intro P ok f hf step z base
  let b := Term.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0))
  apply (ok _).back (((call Term.var (.lam (.lam b)) h.sn).left f).left z)
  apply (ok _).back ((call (snoc m Term.var) (.lam b) hf).left z)
  apply (ok _).back (call (snoc f (snoc m Term.var)) b ((ok 0).sn base))
  exact step n _ (h P ok f hf step z base)

theorem num_ok (n) : NatAt n (num n) := by
  induction n with
  | zero => exact zero_ok
  | succ n ih => exact ih.succ

end FrontierResearch.SNDiag
