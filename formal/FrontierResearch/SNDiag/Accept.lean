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

end FrontierResearch.SNDiag

/- The general search accepts any representative of the input. The paired
input of the completeness proof need not be a syntactic Church numeral. -/
namespace FrontierResearch.Total
open Counter SNDiag

theorem rounds_at {f : Regs → Nat} {b : Term} (hb : Represents f b)
    (n k : Nat) {x : Term} (nx : NatAt n x) :
    Move (self (worker b) x (num k))
      (if f (args (input 0) n k) = 0 then ident
        else self (worker b) x (num (k+1))) := by
  exact round_move hb (worker_sn hb) nx (num_ok k)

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
    · exact ih _ h (k := k+1) rfl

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

end FrontierResearch.Total

namespace FrontierResearch.SNDiag
open Counter

/- The original one-argument construction specializes the same proof. -/
theorem rounds (hb : Represents f b) (n k : Nat) :
    Move (self (worker b) (num n) (num k))
      (if f (args (input 0) n k) = 0 then ident
        else self (worker b) (num n) (num (k+1))) :=
  Total.rounds_at hb n k (num_ok n)

theorem witness (hb : Represents f b) (sn : Strong (self (worker b) (num n) (num k))) :
    ∃ i, succeeds f n i :=
  Total.witness_at hb n (num_ok n) k sn

theorem stops (hb : Represents f b) (h : succeeds f n i) (le : k ≤ i) :
    Strong (self (worker b) (num n) (num k)) :=
  Total.stops_at hb n (num_ok n) i k h le

theorem search_iff (hb : Represents f b) (n : Nat) :
    Strong (.app (entry b) (num n)) ↔ ∃ k, succeeds f n k :=
  Total.search_at hb n (num_ok n)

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
