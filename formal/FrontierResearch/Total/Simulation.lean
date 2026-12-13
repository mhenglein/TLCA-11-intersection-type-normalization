import FrontierResearch.SNDiag.Family
import FrontierResearch.Counter.Arithmetic
import FrontierResearch.Choices.Test

namespace FrontierResearch.Total
open FrontierResearch Counter Counter.Coding Marker SNDiag

/-! A small binary-input extension of the search lemma.  This file is a
    scoped subproof for Q022.  It does not yet package the universal input
    quantifier into a finite theory. -/

theorem rounds_at {f : Regs → Nat} {b : Term} (hb : Represents f b)
    (n k : Nat) {x : Term} (nx : NatAt n x) :
    Move (self (worker b) x (num k))
      (if f (args (input 0) n k) = 0 then ident
        else self (worker b) x (num (k+1))) := by
  have e := round_move hb (worker_sn hb) nx (num_ok k)
  exact e

theorem witness_at {f : Regs → Nat} {b : Term} (hb : Represents f b)
    (n : Nat) {x : Term} (nx : NatAt n x) (k : Nat)
    (sn : Strong (self (worker b) x (num k))) :
    ∃ i, succeeds f n i := by
  generalize e : self (worker b) x (num k) = m at sn
  have acc := descent sn
  clear sn
  induction acc generalizing k with
  | intro m _ ih =>
    have h := rounds_at hb n k nx
    rw [e] at h
    split at h
    · exact ⟨k,by assumption⟩
    · exact ih _ h (k := k+1) (by rfl)

theorem stops_at {f : Regs → Nat} {b : Term} (hb : Represents f b)
    (n : Nat) {x : Term} (nx : NatAt n x) (i k : Nat)
    (h : succeeds f n i) (le : k ≤ i) :
    Strong (self (worker b) x (num k)) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d generalizing k with
  | zero =>
    have ke : k = i := by omega
    subst k
    have e := rounds_at hb n i nx
    unfold succeeds at h
    rw [if_pos h] at e
    exact e.back id_sn
  | succ d ih =>
    apply (rounds_at hb _ _ nx).back
    split
    · exact id_sn
    · exact ih (k := k+1) (by omega)

theorem search_at {f : Regs → Nat} {b : Term} (hb : Represents f b)
    (n : Nat) {x : Term} (nx : NatAt n x) :
    Strong (.app (entry b) x) ↔ ∃ k, succeeds f n k := by
  have first : Hop (.app (entry b) x) (self (worker b) x (num 0)) :=
    call (fun _ => worker b) (self (.var 1) (.var 0) zero) nx.sn
  constructor
  · intro sn
    exact witness_at hb n nx 0 (sn.inv first.step)
  · rintro ⟨i,h⟩
    exact first.back (stops_at hb n nx i 0 h (Nat.zero_le _))

def swap : Nat → Term
  | 0 => .var 1
  | 1 => .var 0
  | _+2 => zero

def pairBody (b : Term) := subst swap b
def pairTerm (b : Term) := Term.lam (Term.lam (pairBody b))

def pairApply (b : Term) (p n : Nat) :=
  Term.app (Term.app (pairTerm b) (num p)) (num n)

def pairSubst (b : Term) (p n : Nat) :=
  subst (fun i => if i = 0 then num p else if i = 1 then num n else zero) b

private theorem rename_num (r : Nat → Nat) (k : Nat) : rename r (num k) = num k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : rename r next = next := by rfl
    simp [num, rename, hn, ih]

private theorem subst_lift_var (m : Term) : subst (lift Term.var) m = m := by
  have e : lift Term.var = Term.var := by
    funext i
    cases i <;> rfl
  rw [e, subst_var]

private theorem snoc_one (u : Term) : snoc u Term.var = one u := by
  funext i
  cases i <;> rfl

theorem pair_endpoint (b : Term) (p n : Nat) :
    subst (snoc (num n) Term.var) (subst (lift (one (num p))) (pairBody b)) =
      pairSubst b p n := by
  simp only [pairSubst, pairBody]
  rw [subst_subst, subst_subst]
  congr 1
  funext i
  cases i with
  | zero => simp [swap, one, lift, subst, snoc, rename_num]
  | succ i =>
    cases i with
    | zero => simp [swap, one, lift, subst, snoc, rename_num]
    | succ i => simp [swap, one, lift, zero, subst]

theorem pair_steps (b : Term) (p n : Nat) :
    Steps (pairApply b p n) (pairSubst b p n) := by
  have first : Step (Term.app (pairTerm b) (num p))
      (inst (Term.lam (pairBody b)) (num p)) := by
    exact .beta _ _
  have second : Step
      (Term.app (inst (Term.lam (pairBody b)) (num p)) (num n))
      (subst (one (num n)) (subst (lift (one (num p))) (pairBody b))) := by
    change Step (Term.app (Term.lam (subst (lift (one (num p))) (pairBody b))) (num n)) _
    exact .beta _ _
  change Steps (Term.app (Term.app (pairTerm b) (num p)) (num n)) (pairSubst b p n)
  refine .cons (.left first) (.cons second ?_)
  change Steps (subst (snoc (num n) Term.var) (subst (lift (one (num p))) (pairBody b)))
    (pairSubst b p n)
  rw [pair_endpoint]
  exact .refl _

theorem pairBody_at {b : Term} (hb : Represents (fun s : Regs => link (s 0) (s 1)) b)
    (p n : Nat) : NatAt (link p n) (subst (fun i => if i = 0 then num p else if i = 1 then num n else zero) b) := by
  let s : Regs := fun i => if i = 0 then p else if i = 1 then n else 0
  refine hb s (fun i => if i = 0 then num p else if i = 1 then num n else zero) ?_
  intro i
  dsimp [s]
  by_cases h0 : i = 0
  · subst i; simpa using num_ok p
  by_cases h1 : i = 1
  · subst i; simpa using num_ok n
  simp [h0,h1,zero_ok]

theorem pairApply_at {b : Term}
    (hb : Represents (fun s : Regs => link (s 0) (s 1)) b) (p n : Nat) :
    NatAt (link p n) (pairApply b p n) := by
  have hp := call Term.var (Term.lam (pairBody b)) (num_ok p).sn
  have hn := call Term.var (subst (lift (one (num p))) (pairBody b)) (num_ok n).sn
  have base := pairBody_at hb p n
  have endpoint : NatAt (link p n)
      (subst (snoc (num n) Term.var) (subst (lift (one (num p))) (pairBody b))) := by
    rw [pair_endpoint]
    exact base
  have hp' : Hop (Term.app (Term.app (pairTerm b) (num p)) (num n))
      (Term.app (subst (one (num p)) (Term.lam (pairBody b))) (num n)) := by
    simpa [pairTerm, pairBody, subst_var, snoc_one, one, lift, snoc] using hp.left (num n)
  have hn' : Hop
      (Term.app (subst (one (num p)) (Term.lam (pairBody b))) (num n))
      (subst (snoc (num n) Term.var) (subst (lift (one (num p))) (pairBody b))) := by
    simpa [subst_var, subst_lift_var, subst, one, snoc_one] using hn
  change NatAt (link p n) (Term.app (Term.app (pairTerm b) (num p)) (num n))
  exact (nat_stable _).back hp' ((nat_stable _).back hn' endpoint)

theorem pairTerm_closed (b : Term) : width (pairTerm b) = 0 := by
  have h : width (pairBody b) ≤ 2 := by
    apply bound_sub b swap
    intro i
    cases i with
    | zero => simp [swap, width]
    | succ i =>
      cases i with
      | zero => simp [swap, width]
      | succ i => simp [swap, width, zero]
  simp only [pairTerm, width]
  omega

private theorem subst_agree (m : Term)
    (e : ∀ i, i < width m → s i = t i) : subst s m = subst t m := by
  induction m generalizing s t with
  | var i => exact e i (Nat.lt_succ_self i)
  | app f u ihf ihu =>
    have l := ihf (s := s) (t := t)
      (fun i h => e i (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)))
    have r := ihu (s := s) (t := t)
      (fun i h => e i (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _)))
    simp only [subst,l,r]
  | lam b ih =>
    apply congrArg Term.lam
    apply ih
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      have eq := e j (by simp only [width] at hj ⊢; omega)
      simp only [lift,eq]

private theorem subst_closed (m : Term) (h : width m = 0) (s : Nat → Term) :
    subst s m = m := by
  calc
    subst s m = subst Term.var m := subst_agree m (s := s) (t := Term.var)
      (fun i hi => False.elim (Nat.not_lt_zero _ (h ▸ hi)))
    _ = m := subst_var m

def binaryBody (b q : Term) :=
  Term.app (entry b) (Term.app (Term.app (pairTerm q) (.var 1)) (.var 0))

def binaryTerm (b q : Term) := Term.lam (Term.lam (binaryBody b q))

theorem binaryTerm_closed (b q : Term) : width (binaryTerm b q) = 0 := by
  have hb := entry_closed b
  have hq := pairTerm_closed q
  simp [binaryTerm, binaryBody, width, hb, hq]

theorem binary_endpoint (b q : Term) (p n : Nat) :
    subst (snoc (num n) Term.var)
        (subst (lift (one (num p))) (binaryBody b q)) =
      Term.app (entry b) (pairApply q p n) := by
  have hb := entry_closed b
  have hq := pairTerm_closed q
  simp only [binaryBody, pairApply]
  simp [subst, one, lift, snoc, rename_num, subst_closed _ hb, subst_closed _ hq]

theorem binary_test {f : Regs → Nat} (hf : Prim f) :
    ∃ m : Term, width m = 0 ∧ ∀ p n : Nat,
      Strong (Term.app (Term.app m (num p)) (num n)) ↔
        ∃ k, succeeds f (link p n) k := by
  obtain ⟨b,hb⟩ := represent hf
  obtain ⟨q,hq⟩ := represent (Counter.Prim.pair (Counter.Prim.arg 0) (Counter.Prim.arg 1))
  refine ⟨binaryTerm b q, binaryTerm_closed b q, fun p n => ?_⟩
  have h1 := call Term.var (Term.lam (binaryBody b q)) (num_ok p).sn
  have h2 := call Term.var (subst (lift (one (num p))) (binaryBody b q)) (num_ok n).sn
  have mid : subst (one (num p)) (Term.lam (binaryBody b q)) =
      Term.lam (subst (lift (one (num p))) (binaryBody b q)) := by rfl
  have h1' : Hop (Term.app (Term.app (binaryTerm b q) (num p)) (num n))
      (Term.app (Term.lam (subst (lift (one (num p))) (binaryBody b q))) (num n)) := by
    have h := h1.left (num n)
    rw [snoc_one] at h
    rw [mid] at h
    simpa [binaryTerm, subst_var, snoc_one, one, lift, snoc] using h
  have h2' : Hop
      (Term.app (Term.lam (subst (lift (one (num p))) (binaryBody b q))) (num n))
      (subst (snoc (num n) Term.var) (subst (lift (one (num p))) (binaryBody b q))) := by
    simpa [subst_var, subst_lift_var, snoc_one, one, lift, snoc] using h2
  constructor
  · intro h
    have h' := h.inv h1'.step
    have h'' := h'.inv h2'.step
    rw [binary_endpoint] at h''
    exact (search_at hb (link p n) (pairApply_at hq p n)).mp h''
  · rintro ⟨k,hk⟩
    apply h1'.back
    apply h2'.back
    rw [binary_endpoint]
    exact (search_at hb (link p n) (pairApply_at hq p n)).mpr ⟨k,hk⟩

theorem binary (P : Program) :
    ∃ m : Term, width m = 0 ∧ ∀ p n : Nat,
      Strong (Term.app (Term.app m (num p)) (num n)) ↔ Accept P (link p n) := by
  obtain ⟨m,hm,h⟩ := binary_test (Choices.primitive P)
  refine ⟨m,hm,fun p n => ?_⟩
  apply (h p n).trans
  simpa [succeeds] using (Choices.exact_test P (link p n)).symm

end FrontierResearch.Total
