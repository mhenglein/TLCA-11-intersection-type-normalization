import FrontierResearch.SSTS.Growth

namespace FrontierResearch.SSTS
open Trace

theorem unroll (h : Build R k c) : SSTS01 R := by
  induction c generalizing k with
  | stop i =>
    cases h.1 with
    | stop op row =>
      cases stop_op (side_op op (by simp)).1
      simp [finish,entries,Z,guardLabel,sym] at row
  | move i j c ih =>
    cases h.1 with
    | move op _ row _ =>
      obtain ⟨t,_,rfl⟩ := move_op (side_op op (by simp)).1
      simp [motion,entries,guardLabel,sym,Z] at row
  | grow i c ih =>
    have op : (side R k)[i]? = some (.grow expand) ∨
        (side R k)[i]? = some (.grow start) := by
      cases h.1 with
      | grow x _ _ =>
        rcases grow_op (side_op x (by simp)).1 with rfl | rfl
        · exact .inl x
        · exact .inr x
    rcases op with op | op
    · exact ih ((grow_build op).mp h)
    · exact ⟨k,decode_run ((start_build op).mp h) (by simp)⟩

theorem prepend (h : Build R k c) : Accepts (instanceOf R) := by
  induction k generalizing c with
  | zero => exact initial.mpr ⟨c,h⟩
  | succ k ih =>
    obtain ⟨i,op,_⟩ := fixed_index (R := R) (x := .grow expand) (by simp [ops]) k
    exact ih ((grow_build op).mpr h)

theorem accepts_iff (R : Rules) : Accepts (instanceOf R) ↔ SSTS01 R := by
  constructor
  · intro h
    obtain ⟨_,b⟩ := initial.mp h
    exact unroll b
  · rintro ⟨k,h⟩
    have l : Letters R (List.replicate (k+1) 0) := by
      intro a ha
      have e := (List.mem_replicate.mp ha).2
      simp [alphabet,e]
    obtain ⟨c,t⟩ := encode_run h (by simp) l
    obtain ⟨i,op,_⟩ := fixed_index (R := R) (x := .grow start) (by simp [ops]) k
    exact prepend ((start_build op).mpr t)

/-- Finite list and type constructors only. The word length never enters the map. -/
def reduce (R : Rules) : Theory := equations (instanceOf R)

theorem single (R : Rules) : (reduce R).length = 1 := rfl

theorem safe_iff (R : Rules) : Safe (reduce R) ↔ ¬ SSTS01 R := by
  rw [reduce,Probe.safe_iff_no_program (covered R),accepts_iff]

theorem reduction (R : Rules) : SSTS01 R ↔ ¬ FiniteSafe (reduce R) := by
  rw [finite_iff,safe_iff]
  exact ⟨fun h no => no h, Classical.byContradiction⟩

/-- Any proposed Boolean safety test would decide SSTS01 by composition
with the explicit reduction and a single Boolean negation. -/
def reverseAnswer (test : Theory → Bool) (R : Rules) := !(test (reduce R))

theorem reverse_correct (test : Theory → Bool)
    (correct : ∀ E, E.length = 1 → (test E = true ↔ FiniteSafe E)) (R : Rules) :
    reverseAnswer test R = true ↔ SSTS01 R := by
  rw [reduction, ← correct _ (single R)]
  simp [reverseAnswer]

end FrontierResearch.SSTS
