import FrontierResearch.SNDiag.Search
import FrontierResearch.Counter.Arithmetic

namespace FrontierResearch.SNDiag
open Counter

theorem descent (sn : Strong m) : Acc (fun n m => Move m n) m := by
  induction sn with
  | intro m _ ih =>
    constructor
    rintro n ⟨z,h,p⟩
    have a := ih z h.step
    cases p with
    | refl => exact a
    | cons t q => exact a.inv ⟨_,t,q⟩

def succeeds (f : Regs → Nat) (n k : Nat) := f (args (input 0) n k) = 0

theorem rounds (hb : Represents f b) (n k : Nat) :
    Move (self (worker b) (num n) (num k))
      (if f (args (input 0) n k) = 0 then ident
        else self (worker b) (num n) (num (k+1))) := by
  have e := round_move hb (worker_sn hb) (num_ok n) (num_ok k)
  exact e

theorem witness (hb : Represents f b) (sn : Strong (self (worker b) (num n) (num k))) :
    ∃ i, succeeds f n i := by
  generalize e : self (worker b) (num n) (num k) = m at sn
  have acc := descent sn
  clear sn
  induction acc generalizing k with
  | intro m _ ih =>
    have h := rounds hb n k
    rw [e] at h
    split at h
    · exact ⟨k,by assumption⟩
    · exact ih _ h (k := k+1) rfl

theorem stops (hb : Represents f b) (h : succeeds f n i) (le : k ≤ i) :
    Strong (self (worker b) (num n) (num k)) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d generalizing k with
  | zero =>
    have ke : k = i := by omega
    subst k
    have e := rounds hb n i
    unfold succeeds at h
    rw [if_pos h] at e
    exact e.back id_sn
  | succ d ih =>
    apply (rounds hb _ _).back
    split
    · exact id_sn
    · exact ih (k := k+1) (by omega)

theorem search_iff (hb : Represents f b) (n : Nat) :
    Strong (.app (entry b) (num n)) ↔ ∃ k, succeeds f n k := by
  have first : Hop (.app (entry b) (num n)) (self (worker b) (num n) (num 0)) :=
    call (fun _ => worker b) (self (.var 1) (.var 0) zero) (num_ok n).sn
  constructor
  · intro sn
    exact witness hb (sn.inv first.step)
  · rintro ⟨i,h⟩
    exact first.back (stops hb h (Nat.zero_le _))

/-- The search must inspect more than the first candidate. -/
theorem at_two : ∃ m, width m = 0 ∧ ∀ n, Strong (.app m (num n)) := by
  have h : Prim (fun s => if s 0 = 2 then 0 else 1) :=
    (Prim.arg 0).eq (.lit 2) (.lit 0) (.lit 1)
  obtain ⟨b,hb⟩ := represent h
  exact ⟨entry b,entry_closed b,fun n => (search_iff hb n).mpr ⟨2,rfl⟩⟩

theorem never : ∃ m, width m = 0 ∧ ∀ n, ¬ Strong (.app m (num n)) := by
  obtain ⟨b,hb⟩ := represent (.lit 1)
  refine ⟨entry b,entry_closed b,fun n h => ?_⟩
  obtain ⟨_,e⟩ := (search_iff hb n).mp h
  exact Nat.succ_ne_zero 0 e

end FrontierResearch.SNDiag
