import FrontierResearch.Probe.Slots
import FrontierResearch.Trace.Controls

namespace FrontierResearch.Probe
open Marker Trace

def Active (σ : Nat → Term) (m : Term) := ¬ Inert (subst σ m)

theorem Active.no_hole (h : Active σ m) (hs : Fits w σ) (p : Plain w m) : False :=
  h (p.inert _ hs)

theorem Active.step (h : Active σ m) (hs : Fits w σ) (b : Back w m z) : Active σ z :=
  fun k => h (k.expand (b.expands hs))

theorem no_var (h : Head (.var i) z) : False := by cases h

theorem no_one (h : Head (.app (.var i) f) z) : False := by
  cases h with
  | left b => cases b

theorem no_two (h : Head (.app (.app (.var i) u) m) z) : False := by
  cases h with
  | left b => exact no_one b

theorem role_step (t : Role a w m) (hs : Fits w σ) (act : Active σ m)
    (b : Head m z) : Role a w z := by
  cases t with
  | hole p => exact (act.no_hole hs p).elim
  | token => cases b
  | back k child => rw [b.unique k.head]; exact child

theorem cell_step (t : Cell s a w m) (hs : Fits w σ) (act : Active σ m)
    (b : Head m z) : Cell s a w z := by
  cases t with
  | hole p => exact (act.no_hole hs p).elim
  | stop => cases b
  | grow => exact (no_one b).elim
  | move => exact (no_two b).elim
  | back k child => rw [b.unique k.head]; exact child

theorem shared_role (t : Role a w m) (hs : Fits w σ) (act : Active σ m) :
    ∃ j, ∀ ⦃v b⦄, Fits v σ → Role b v m → v j = .slot (.mark b) := by
  induction t with
  | hole p => exact (act.no_hole hs p).elim
  | @token w i e =>
    refine ⟨i,?_⟩
    intro v b hv u
    cases u with
    | hole p => exact (act.no_hole hv p).elim
    | token k => exact k
    | back k _ => exact (no_var k.head).elim
  | back k _ ih =>
    obtain ⟨j,hj⟩ := ih hs (act.step hs k)
    exact ⟨j,fun v b hv u => hj hv (role_step u hv act k.head)⟩

theorem stop_inv (t : Cell s a w (.var i)) (hs : Fits w σ) (h : Active σ (.var i)) :
    ∃ xs, w i = .slot (.stop xs) ∧ Slot.stop xs ∈ s.slots ∧ a ∈ entries xs := by
  cases t with
  | hole p => exact (h.no_hole hs p).elim
  | stop e l k => exact ⟨_,e,l,k⟩
  | back k _ => exact (no_var k.head).elim

theorem grow_inv (t : Cell s a w (.app (.var i) f)) (hs : Fits w σ)
    (h : Active σ (.app (.var i) f)) :
    ∃ xs ds, w i = .slot (.grow xs) ∧ Slot.grow xs ∈ s.slots ∧ (ds,a) ∈ entries xs ∧
      ∀ p ∈ entries ds, Cell s p.2 (enter w p.1) (child f) := by
  cases t with
  | hole p => exact (h.no_hole hs p).elim
  | grow e l k a => exact ⟨_,_,e,l,k,a⟩
  | back k _ => exact (no_one k.head).elim

theorem move_inv (t : Cell s a w (.app (.app (.var i) u) m)) (hs : Fits w σ)
    (h : Active σ (.app (.app (.var i) u) m)) :
    ∃ xs r b, w i = .slot (.move xs) ∧ Slot.move xs ∈ s.slots ∧ (r,b,a) ∈ entries xs ∧
      Role r w u ∧ Cell s b w m := by
  cases t with
  | hole p => exact (h.no_hole hs p).elim
  | move e l k r c => exact ⟨_,_,_,e,l,k,r,c⟩
  | back k _ => exact (no_two k.head).elim

end FrontierResearch.Probe
