import FrontierResearch.Probe.Trees

namespace FrontierResearch.Probe
open Marker Trace

def atoms (s : Instance) : Nat → Pred
  | 0 => Point Inert
  | i+1 => if i%2 = 0 then Role (i/2) else Cell s (i/2)

theorem good_atoms (s : Instance) (i : Nat) : Good (atoms s i) := by
  cases i with
  | zero => exact good_point (.atom 0)
  | succ i =>
    rw [atoms]
    split
    · exact good_role _
    · exact good_cell _ _

theorem sem_role (s : Instance) (i : Nat) : Sem (atoms s) (role i) = Role i := by
  simp [role,Sem,atoms]

theorem sem_label (s : Instance) (i : Nat) : Sem (atoms s) (label i) = Cell s i := by
  simp only [label,Sem,atoms, if_neg (show ¬ (2*i+1)%2 = 0 by omega),
    show (2*i+1)/2 = i by omega]

theorem sem_combine (xs : Trace.Bundle α) (f : α → Ty) :
    Sem v (combine f xs) w m ↔ ∀ x ∈ entries xs, Sem v (f x) w m := by
  rcases xs with ⟨x,xs⟩
  induction xs with
  | nil => simp [combine,entries]
  | cons y ys ih =>
    change Sem v (f y) w m ∧ Sem v (combine f (x,ys)) w m ↔ _
    rw [ih]
    simp only [entries,List.forall_mem_cons]
    exact and_left_comm

theorem sem_demand (ds : Demand) :
    Sem (atoms s) (demand ds) w f ↔
      ∀ p ∈ entries ds, Arrow (Role p.1) (Cell s p.2) w f := by
  simp only [demand,sem_combine,Sem,sem_role,sem_label]

theorem slot_typed (hx : x ∈ s.slots) (e : w i = Name.slot x) :
    Sem (atoms s) (symbolic x) w (.var i) := by
  cases x with
  | mark a => rw [symbolic,sem_role]; exact .token e
  | stop xs =>
    rw [symbolic,sem_combine]
    intro a ha
    rw [sem_label]
    exact .stop e hx ha
  | grow xs =>
    rw [symbolic,sem_combine]
    intro p hp
    rw [Sem,sem_label]
    intro v r hr f hf
    refine Cell.grow ((hr _).trans e) hx hp ?_
    intro q hq
    exact (sem_demand _ |>.mp hf q hq) (Map.shifted _ (.slot (.mark q.1)))
      (u := .var 0) (.token rfl)
  | move xs =>
    rw [symbolic,sem_combine]
    intro p hp
    rw [Sem,Sem,sem_role,sem_label,sem_label]
    intro v r hr u hu z t ht m hm
    exact Cell.move ((ht _).trans ((hr _).trans e)) hx hp (role_ren hu ht) hm

/-- This uses only the atomic and logical soundness obligations. The remaining
premise is the trace extraction problem. -/
theorem safe_if_test (s : Instance)
    (h : ∀ w m, Sem (atoms s) (T s) w m → Point (Real (U s)) w m) :
    Safe (equations s) := safe_of_observations (good_atoms s) rfl h

end FrontierResearch.Probe
