import FrontierResearch.Extract.Program

namespace FrontierResearch.Probe
open Marker Trace

theorem represent (s : Instance) (w : World) : ∃ r, Represents s w s.slots r := by
  have all : ∀ i, ∃ j : Nat, ∀ x, w i = .slot x → x ∈ s.slots → s.slots[j]? = some x := by
    intro i
    cases w i with
    | plain => exact ⟨0,fun _ h => by cases h⟩
    | slot x =>
      by_cases hx : x ∈ s.slots
      · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
        exact ⟨j,fun y h _ => by cases h; exact hj⟩
      · exact ⟨0,fun y h k => by cases h; exact (hx k).elim⟩
  exact ⟨fun i => Classical.choose (all i),fun i x => Classical.choose_spec (all i) x⟩

def Test (s : Instance) (a b : Ty) : Prop :=
  ∀ w m, Sem (atoms s) a w m → Point (Real b) w m

theorem lift_input (h : Test s a b) (hx : x ∈ s.slots) :
    Test s (.arr (symbolic x) a) (.arr (actual x) b) := by
  intro w m t σ hs u hu
  have token := slot_typed (s := s) (w := shift w (.slot x)) (i := 0) hx rfl
  have app := Arrow.apply (P := Sem (atoms s) (symbolic x)) (Q := Sem (atoms s) a)
    (Arrow.ren t (Map.shifted w (.slot x))) token
  have k := h _ _ app _ (hs.push (u := u) (x := .slot x) hu)
  rw [subst,realize_push] at k
  exact k

theorem lift_inputs (h : Test s a b) (xs : List Slot) (ok : ∀ x ∈ xs, x ∈ s.slots) :
    Test s (Trace.curry symbolic xs a) (Trace.curry actual xs b) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    exact ih (lift_input h (ok _ List.mem_cons_self))
      (fun y hy => ok y (List.mem_cons_of_mem _ hy))

theorem demand_test (cov : Covered s) (reject : ¬ Accepts s) :
    Test s (demand s.goal) (.arr Y N) := by
  intro w m t σ hs u hu
  apply real_N.mpr
  apply Classical.byContradiction
  intro act
  have rows (p : Nat × Nat) (hp : p ∈ entries s.goal) :
      Cell s p.2 (enter w p.1) (child m) :=
    (sem_demand _ |>.mp t p hp) (Map.shifted w (.slot (.mark p.1))) (u := .var 0) (.token rfl)
  have fits (i : Nat) : Fits (enter w i) (snoc u σ) :=
    hs.push (x := .slot (.mark i)) hu
  have active : Active (snoc u σ) (child m) := by
    unfold Active
    rw [realize_child]
    exact act
  obtain ⟨r,rep⟩ := represent s w
  obtain ⟨c,hc⟩ := extract cov (rows s.goal.1 List.mem_cons_self) (fits _) active (upRen r)
  exact reject ⟨c,fun p hp => hc (fits p.1) (rep.push _) (rows p hp)⟩

theorem safe_iff_no_program (cov : Covered s) : Safe (equations s) ↔ ¬ Accepts s := by
  refine ⟨fun h a => accepted_unsafe a h,fun reject => ?_⟩
  exact safe_if_test s (lift_inputs (demand_test cov reject) s.slots (fun _ hx => hx))

theorem split_safe : Safe (equations splitTable) := by
  have covered : Covered splitTable := by
    intro xs r b a h
    simp [splitTable] at h
  exact (safe_iff_no_program covered).mpr split_control.2.2

end FrontierResearch.Probe
