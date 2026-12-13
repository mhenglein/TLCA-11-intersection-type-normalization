import FrontierResearch.SSTS.Decode

namespace FrontierResearch.SSTS
open Trace

def phase (i : Nat) := if i = 0 then P else M

def Build (R : Rules) (k : Nat) (c : Code) : Prop :=
  Checks (side R k) c Z ∧ ∀ i, i ≤ k → Checks (cell R k i) c (phase i)

theorem initial : Accepts (instanceOf R) ↔ ∃ c, Build R 0 c := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,h (D,Z) (by simp [instanceOf,entries]),?_⟩
    intro i hi
    have e : i = 0 := by omega
    subst i
    exact h (D,P) List.mem_cons_self
  · rintro ⟨c,h⟩
    refine ⟨c,fun p hp => ?_⟩
    simp [instanceOf,entries] at hp
    rcases hp with rfl | rfl
    · exact h.2 0 (by omega)
    · exact h.1

theorem grow_iff {i : Nat} (e : g[i]? = some (.grow xs)) :
    Checks g (.grow i c) a ↔
      ∃ ds, (ds,a) ∈ entries xs ∧ ∀ p ∈ entries ds, Checks (.mark p.1 :: g) c p.2 := by
  constructor
  · intro h
    cases h with
    | grow x k sub => rw [e] at x; cases x; exact ⟨_,k,sub⟩
  · rintro ⟨ds,k,sub⟩
    exact .grow e k sub

theorem expand_side {i : Nat} (op : g[i]? = some (.grow expand)) :
    Checks g (.grow i c) Z ↔ Checks (.mark L :: g) c P ∧ Checks (.mark D :: g) c Z := by
  rw [grow_iff op]
  simp [expand,entries,Z,P,M]

theorem expand_cell {i : Nat} (op : g[i]? = some (.grow expand)) (j : Nat) :
    Checks g (.grow i c) (phase j) ↔
      Checks (.mark (if j = 0 then Rgt else D) :: g) c M := by
  rw [grow_iff op]
  cases j <;> simp [expand,entries,phase,Z,P,M]

theorem start_side {i : Nat} (op : g[i]? = some (.grow start)) :
    Checks g (.grow i c) Z ↔ Checks (.mark D :: g) c guardLabel := by
  rw [grow_iff op]
  simp [start,entries,Z,P,M]

theorem start_cell {i : Nat} (op : g[i]? = some (.grow start)) (j : Nat) :
    Checks g (.grow i c) (phase j) ↔ Checks (.mark D :: g) c (sym 0) := by
  rw [grow_iff op]
  cases j <;> simp [start,entries,phase,Z,P,M]

theorem grow_build {i : Nat} (op : (side R k)[i]? = some (.grow expand)) :
    Build R k (.grow i c) ↔ Build R (k+1) c := by
  have other := (side_op op (by simp)).2
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨h0,hs⟩ := (expand_side op).mp s
    refine ⟨by rw [side_succ]; exact hs,?_⟩
    intro j hj
    cases j with
    | zero => rw [cell_zero]; exact h0
    | succ j =>
      rw [cell_succ]
      exact (expand_cell (other _) j).mp (h _ (by omega))
  · rintro ⟨s,h⟩
    have h0 := h 0 (by omega)
    rw [cell_zero] at h0
    rw [side_succ] at s
    refine ⟨(expand_side op).mpr ⟨h0,s⟩,?_⟩
    intro j hj
    have v := h (j+1) (by omega)
    rw [cell_succ] at v
    exact (expand_cell (other _) j).mpr v

theorem start_build {i : Nat} (op : (side R k)[i]? = some (.grow start)) :
    Build R k (.grow i c) ↔ Row R k c (List.replicate (k+1) 0) := by
  have other := (side_op op (by simp)).2
  constructor
  · rintro ⟨s,h⟩
    refine ⟨(start_side op).mp s,?_⟩
    intro j a ha
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp ha
    simp at bound
    have e := (List.mem_replicate.mp (List.mem_of_getElem? ha)).2
    rw [e]
    exact (start_cell (other _) j).mp (h j (by omega))
  · rintro ⟨s,h⟩
    refine ⟨(start_side op).mpr s,?_⟩
    intro j hj
    exact (start_cell (other _) j).mpr (h j 0 (by simp [show j < k+1 by omega]))

end FrontierResearch.SSTS
