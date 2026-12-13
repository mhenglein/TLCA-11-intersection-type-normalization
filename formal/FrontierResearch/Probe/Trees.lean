import FrontierResearch.Marker.Transfer
import FrontierResearch.Trace.Compile

namespace FrontierResearch.Probe
open Marker Trace

inductive Role (a : Nat) : Pred where
  | hole : Plain w m → Role a w m
  | token : w i = .slot (.mark a) → Role a w (.var i)
  | back : Back w m z → Role a w z → Role a w m

def enter (w : World) (i : Nat) := shift w (.slot (.mark i))
def child (f : Term) := Term.app (rename Nat.succ f) (.var 0)

inductive Cell (s : Instance) : Nat → Pred where
  | hole : Plain w m → Cell s a w m
  | stop : w i = .slot (.stop xs) → Slot.stop xs ∈ s.slots →
      a ∈ entries xs → Cell s a w (.var i)
  | grow : w i = .slot (.grow xs) → Slot.grow xs ∈ s.slots →
      (ds,a) ∈ entries xs →
      (∀ p ∈ entries ds, Cell s p.2 (enter w p.1) (child f)) →
      Cell s a w (.app (.var i) f)
  | move : w i = .slot (.move xs) → Slot.move xs ∈ s.slots →
      (r,b,a) ∈ entries xs → Role r w u → Cell s b w m →
      Cell s a w (.app (.app (.var i) u) m)
  | back : Back w m z → Cell s a w z → Cell s a w m

theorem role_ren (h : Role a w m) (e : Marker.Map w v r) : Role a v (rename r m) := by
  induction h generalizing v r with
  | hole p => exact .hole (p.ren e)
  | token u => exact .token ((e _).trans u)
  | back b _ ih => exact .back (b.ren e) (ih e)

theorem child_ren (r : Nat → Nat) (m : Term) :
    rename (upRen r) (child m) = child (rename r m) := by
  simp only [child,rename,rename_twice]
  rfl

theorem cell_ren (h : Cell s a w m) (e : Marker.Map w v r) :
    Cell s a v (rename r m) := by
  induction h generalizing v r with
  | hole p => exact .hole (p.ren e)
  | stop u l k => exact .stop ((e _).trans u) l k
  | grow u l k _ ih =>
    refine .grow ((e _).trans u) l k ?_
    intro p hp
    rw [← child_ren]
    exact ih p hp (e.extend _)
  | move u l k arg _ ih => exact .move ((e _).trans u) l k (role_ren arg e) (ih e)
  | back b _ ih => exact .back (b.ren e) (ih e)

theorem role_real (h : Role a w m) : Point (Real Y) w m := by
  induction h with
  | hole p => exact (good_point _).plain p
  | @token w i u =>
    intro σ hσ
    have k := hσ i
    rw [u] at k
    exact k
  | back b _ ih => exact (good_point _).back b ih

theorem realize_slot (e : w i = Name.slot x) (hσ : Fits w σ) :
    Real (actual x) (σ i) := by
  have k := hσ i
  rw [e] at k
  exact k

theorem realize_child (σ : Nat → Term) (u f : Term) :
    subst (snoc u σ) (child f) = .app (subst σ f) u := by
  rw [child,subst,realize_push]
  rfl

theorem cell_real (h : Cell s a w m) : Point (Real H) w m := by
  induction h with
  | hole p => exact (good_point _).plain p
  | stop e _ _ => exact fun _ hσ => realize_slot e hσ
  | @grow w xs ds a f i e _ _ _ ih =>
    intro σ hσ
    have k : Real K (σ i) := realize_slot e hσ
    apply k.1 (subst σ f)
    intro u hu
    have t := ih ds.1 List.mem_cons_self _ (hσ.push (x := .slot (.mark ds.1.1)) (u := u) hu)
    rw [realize_child] at t
    exact t
  | move e _ _ arg _ ih =>
    intro σ hσ
    have k : Real W (σ _) := realize_slot e hσ
    exact k.1 _ (role_real arg σ hσ) _ (ih σ hσ)
  | back b _ ih => exact (good_point _).back b ih

theorem good_role (a : Nat) : Good (Role a) where
  robust _ _ h := (good_point _).robust (role_real h)
  plain _ _ := .hole
  ren _ _ _ _ e h := role_ren h e
  back _ _ _ := .back

theorem good_cell (s : Instance) (a : Nat) : Good (Cell s a) where
  robust _ _ h := (good_point _).robust (cell_real h)
  plain _ _ := .hole
  ren _ _ _ _ e h := cell_ren h e
  back _ _ _ := .back

end FrontierResearch.Probe
