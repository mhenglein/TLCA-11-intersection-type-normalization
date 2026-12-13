import FrontierResearch.Extract.Invert

namespace FrontierResearch.Probe
open Marker Trace

/-- Cover ambient markers which are actually usable at a move. -/
def Covered (s : Instance) : Prop :=
  ∀ ⦃xs r b a⦄, Slot.move xs ∈ s.slots → (r,b,a) ∈ entries xs → Slot.mark r ∈ s.slots

/-- Match symbolic free indices to program slots. All rows use the same map. -/
def Represents (s : Instance) (w : World) (g : List Slot) (r : Nat → Nat) :=
  ∀ ⦃i x⦄, w i = .slot x → x ∈ s.slots → g[r i]? = some x

theorem Represents.push (h : Represents s w g r) (x : Slot) :
    Represents s (shift w (.slot x)) (x :: g) (upRen r) := by
  intro i y e l
  cases i with
  | zero =>
    change Name.slot x = .slot y at e
    cases e
    rfl
  | succ i => exact h (i := i) e l

theorem grow_active (k : Real K t) (act : ¬ Inert (.app t f)) :
    ∃ u, Real Y u ∧ ¬ Inert (.app f u) := by
  apply Classical.byContradiction
  intro no
  apply act
  apply real_N.mp
  apply k.2 f
  intro u hu
  exact real_N.mpr (Classical.byContradiction fun e => no ⟨u,hu,e⟩)

theorem move_active (k : Real W t) (m : Real Y u) (l : Real H v)
    (act : ¬ Inert (.app (.app t u) v)) : ¬ Inert u ∧ ¬ Inert v := by
  constructor
  · intro h
    exact act (real_N.mp (k.2.1 u (h.real _) v l))
  · intro h
    exact act (real_N.mp (k.2.2 u m v (real_N.mpr h)))

/-- Induct on just one row. The program produced at every fork is independent
of the other worlds and of their assignment of roles to marker indices. -/
theorem extract (cov : Covered s) (t : Cell s a w m) (hs : Fits w σ)
    (act : Active σ m) (r : Nat → Nat) :
    ∃ c, ∀ ⦃v g b⦄, Fits v σ → Represents s v g r → Cell s b v m → Checks g c b := by
  induction t generalizing σ r with
  | hole p => exact (act.no_hole hs p).elim
  | @stop w xs a i e l k =>
    refine ⟨.stop (r i),?_⟩
    intro v g b hv rep t
    obtain ⟨_,eq,mem,row⟩ := stop_inv t hv act
    exact .stop (rep eq mem) row
  | @grow w xs ds a f i e l k _ ih =>
    obtain ⟨u,hu,hact⟩ := grow_active (f := subst σ f) (realize_slot e hs) act
    have ac : Active (snoc u σ) (child f) := by
      unfold Active
      rw [realize_child]
      exact hact
    have fits (b : Nat) : Fits (enter w b) (snoc u σ) := hs.push hu
    obtain ⟨c,hc⟩ := ih ds.1 List.mem_cons_self (fits _) ac (upRen r)
    refine ⟨.grow (r i) c,?_⟩
    intro v g b hv rep t
    obtain ⟨_,_,eq,mem,row,subs⟩ := grow_inv t hv act
    refine .grow (rep eq mem) row ?_
    intro p hp
    exact hc (hv.push (x := .slot (.mark p.1)) hu) (rep.push _) (subs p hp)
  | @move w xs role B a u m i e l k marker sub ih =>
    obtain ⟨hu,hm⟩ := move_active (realize_slot e hs) (role_real marker σ hs)
      (cell_real sub σ hs) act
    obtain ⟨j,hj⟩ := shared_role marker hs hu
    obtain ⟨c,hc⟩ := ih hs hm r
    refine ⟨.move (r i) (r j) c,?_⟩
    intro v g b hv rep t
    obtain ⟨_,_,_,eq,mem,row,arg,tail⟩ := move_inv t hv act
    exact .move (rep eq mem) (rep (hj hv arg) (cov mem row)) row (hc hv rep tail)
  | back back _ ih =>
    obtain ⟨c,hc⟩ := ih hs (act.step hs back) r
    exact ⟨c,fun _ _ _ hv rep u => hc hv rep (cell_step u hv act back.head)⟩

end FrontierResearch.Probe
