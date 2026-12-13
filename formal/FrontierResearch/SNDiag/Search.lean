import FrontierResearch.SNDiag.Choice

namespace FrontierResearch.SNDiag
open Marker Counter

/-- Closing an arbitrary open program by substitution. -/
theorem bound_rename (m : Term) (r : Nat → Nat) (h : ∀ i, i < width m → r i < k) :
    width (rename r m) ≤ k := by
  induction m generalizing r k with
  | var i => exact h i (Nat.lt_succ_self _)
  | app f u l j =>
    rw [rename,width]
    simp only [width] at h
    exact Nat.max_le.mpr ⟨l _ (fun i hi => h i (by omega)),j _ (fun i hi => h i (by omega))⟩
  | lam b ih =>
    rw [rename,width]
    rw [width] at h
    have e := ih (k := k+1) (upRen r) (by
      intro i hi
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ (h i (by omega)))
    omega

theorem bound_sub (m : Term) (s : Nat → Term) (h : ∀ i, width (s i) ≤ k) :
    width (subst s m) ≤ k := by
  induction m generalizing s k with
  | var i => exact h i
  | app f u l j => rw [subst,width]; exact Nat.max_le.mpr ⟨l s h,j s h⟩
  | lam b ih =>
    rw [subst,width]
    have e := ih (k := k+1) (lift s) (by
      intro i
      cases i with
      | zero => exact Nat.succ_le_succ (Nat.zero_le _)
      | succ i =>
        apply bound_rename (s i) Nat.succ
        intro j p
        exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le p (h i)))
    omega

def closed (b u : Term) := subst (fun _ => u) b

theorem closed_width (b : Term) (h : width u = 0) : width (closed b u) = 0 :=
  Nat.eq_zero_of_le_zero (bound_sub b (fun _ => u) (fun _ => Nat.le_of_eq h))

def self (s x y : Term) := Term.app (.app (.app s s) x) y
def again := self (.var 0) (.var 2) (.app next (.var 1))
def stop := Term.lam ident

def two : Nat → Term
  | 0 => .var 0
  | 1 => .var 1
  | _+2 => zero

/-- Both continuations are passed under a lambda. The recursive one uses
a variable until the choice has been made. -/
def roundBody (b : Term) := Term.app
  (.app (.app (choose (subst two b)) stop) (.lam again)) (.var 2)

def worker (b : Term) := closed (.lam (.lam (.lam (roundBody b)))) zero
def entry (b : Term) := closed (.lam (self (.var 1) (.var 0) zero)) (worker b)

theorem entry_closed (b) : width (entry b) = 0 :=
  closed_width _ (closed_width _ (u := zero) rfl)

def stack (s x y : Term) := snoc y (snoc x (snoc s (fun _ => zero)))

theorem test_ok (hb : Represents f b) (nx : NatAt n x) (ky : NatAt k y) (s : Term) :
    NatAt (f (args (input 0) n k)) (subst (stack s x y) (subst two b)) := by
  rw [subst_subst]
  apply hb
  intro i
  match i with
  | 0 => exact ky
  | 1 => exact nx
  | i+2 =>
    change NatAt (input 0 i) zero
    simp only [input,ite_self]
    exact zero_ok

theorem neutral_self (x : Strong u) (y : Strong v) : Strong (self (.var 0) u v) :=
  ((((variable_inert 0).apply (variable_inert 0).strong).apply x).apply y).strong

theorem delay (nx : NatAt n x) (ky : NatAt k y) (s : Term) :
    Strong (subst (stack s x y) (.lam again)) :=
  sn_fun ((call _ again (variable_inert 0).strong).back (neutral_self nx.sn ky.succ.sn))

/-- Every round takes at least one step in the full relation. -/
def Move (m n : Term) := ∃ z, Hop m z ∧ Path z n

theorem Move.back (h : Move m n) (k : Strong n) : Strong m := by
  obtain ⟨_,l,r⟩ := h
  exact l.back (stableSN.restore r k)

theorem round_move (hb : Represents f b) (ss : Strong s) (nx : NatAt n x) (ky : NatAt k y) :
    Move (.app (.app (.app (worker b) s) x) y)
      (if f (args (input 0) n k) = 0 then ident else self s x (.app next y)) := by
  let σ := fun _ : Nat => zero
  refine ⟨_,((call σ (.lam (.lam (roundBody b))) ss).left x).left y,?_⟩
  apply Path.cons ((call (snoc s σ) (.lam (roundBody b)) nx.sn).left y)
  apply Path.cons (call (snoc x (snoc s σ)) (roundBody b) ky.sn)
  apply ((choose_path (test_ok hb nx ky s) (show Strong stop from lam_strong id_sn)
    (delay nx ky s)).left s).trans
  split
  · exact .cons (call Term.var ident ss) .refl
  · exact .cons (call (stack s x y) again ss) .refl

theorem worker_sn (hb : Represents f b) : Strong (worker b) := by
  have h := round_move hb (variable_inert 0).strong zero_ok zero_ok
  apply sn_fun (sn_fun (sn_fun (h.back ?_)))
  split
  · exact id_sn
  · exact neutral_self zero_ok.sn zero_ok.succ.sn

end FrontierResearch.SNDiag
