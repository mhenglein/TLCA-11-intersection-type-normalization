import FrontierResearch.SSTS.Source

namespace FrontierResearch.SSTS
open Trace

def color (i j : Nat) := if i = j then L else if i = j+1 then Rgt else D

def side (R : Rules) (k : Nat) := List.replicate k (Slot.mark D) ++ .mark D :: ops R

def cell (R : Rules) (k i : Nat) :=
  (List.range k).map (fun j => Slot.mark (color i j)) ++ .mark D :: ops R

def runSide (R : Rules) (k : Nat) := Slot.mark D :: side R k
def runCell (R : Rules) (k i : Nat) := Slot.mark D :: cell R k i

theorem side_succ : side R (k+1) = .mark D :: side R k := by
  simp [side,List.replicate_succ]

theorem cell_zero : cell R (k+1) 0 = .mark L :: side R k := by
  simp [cell,List.range_succ_eq_map,color,side,Function.comp_def,List.map_const']

theorem cell_succ : cell R (k+1) (i+1) =
    .mark (if i = 0 then Rgt else D) :: cell R k i := by
  simp [cell,List.range_succ_eq_map,color,Function.comp_def]

variable {j : Nat}

theorem side_mem {x : Slot} (h : (side R k)[j]? = some x) :
    x = .mark D ∨ x ∈ ops R := by
  have u := List.mem_of_getElem? h
  simp [side] at u
  grind

theorem side_op {x : Slot} (h : (side R k)[j]? = some x) (ne : x ≠ .mark D) :
    x ∈ ops R ∧ ∀ i, (cell R k i)[j]? = some x := by
  refine ⟨(side_mem h).resolve_left ne,?_⟩
  intro i
  induction k generalizing j i with
  | zero => exact h
  | succ k ih =>
    rw [side_succ] at h
    cases j with
    | zero => cases h; contradiction
    | succ j =>
      cases i with
      | zero => rw [cell_zero]; exact h
      | succ i => rw [cell_succ]; exact ih (j := j) h i

theorem run_op {x : Slot} (h : (runSide R k)[j]? = some x) (ne : x ≠ .mark D) :
    x ∈ ops R ∧ ∀ i, (runCell R k i)[j]? = some x := by
  cases j with
  | zero => cases h; contradiction
  | succ j => exact side_op (j := j) h ne

theorem fixed_index (hx : x ∈ ops R) (k : Nat) :
    ∃ j : Nat, (side R k)[j]? = some x ∧ ∀ i, (cell R k i)[j]? = some x := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
  refine ⟨k+(j+1),?_,?_⟩
  · simp [side,List.getElem?_append_right,hj]
  · intro i
    simp [cell,List.getElem?_append_right,hj]

theorem run_index (hx : x ∈ ops R) (k : Nat) :
    ∃ j : Nat, (runSide R k)[j]? = some x ∧ ∀ i, (runCell R k i)[j]? = some x := by
  obtain ⟨j,a,b⟩ := fixed_index hx k
  exact ⟨j+1,a,b⟩

theorem edge (j k : Nat) (h : j < k) :
    (runSide R k)[j+1]? = some (.mark D) ∧
    ∀ i, (runCell R k i)[j+1]? = some (.mark (color i j)) := by
  constructor
  · simp [runSide,side,List.getElem?_append_left,h]
  · intro i
    simp [runCell,cell,List.getElem?_append_left,h]

theorem marker_cases (h : (runSide R k)[j]? = some (.mark D)) :
    (∀ i, (runCell R k i)[j]? = some (.mark D)) ∨
    ∃ p, p < k ∧ ∀ i, (runCell R k i)[j]? = some (.mark (color i p)) := by
  cases j with
  | zero => exact .inl fun _ => rfl
  | succ j =>
    by_cases small : j < k
    · exact .inr ⟨j,small,(edge j k small).2⟩
    · left
      have big := Nat.le_of_not_lt small
      simp [runSide,side,List.getElem?_append_right,big] at h
      intro i
      simp [runCell,cell,List.getElem?_append_right,big,h]

end FrontierResearch.SSTS
