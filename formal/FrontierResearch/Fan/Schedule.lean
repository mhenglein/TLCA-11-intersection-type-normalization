import FrontierResearch.Fan.Marks
import FrontierResearch.Counter.TypeCode

namespace FrontierResearch.Cube.Fan
open Counter

/-- Assign the same tuple to each consecutive group at that depth.
Only the first four roles in a group of eight have active pairs. -/
def Rich (W : World) := ∀ i a b c d,
  tier a < 3 → tier b < 3 → tier c < 3 → tier d < 3 →
  ∀ k, ∃ n, k ≤ n ∧ W.job n (8*i) = a ∧ W.job n (8*i+1) = b ∧
    W.job n (8*i+2) = c ∧ W.job n (8*i+3) = d

noncomputable def unpack (k : Nat) : Ty := by
  classical
  exact if h : ∃ t, Coding.ty t = k ∧ tier t < 3 then Classical.choose h else .atom 0

theorem unpack_low (k) : tier (unpack k) < 3 := by
  unfold unpack
  split
  · exact (Classical.choose_spec (by assumption : ∃ t, Coding.ty t = k ∧ tier t < 3)).2
  · decide

theorem unpack_ty (h : tier t < 3) : unpack (Coding.ty t) = t := by
  unfold unpack
  have p : ∃ u, Coding.ty u = Coding.ty t ∧ tier u < 3 := ⟨t,rfl,h⟩
  rw [dif_pos p]
  exact Coding.ty_inj _ _ (Classical.choose_spec p).1

noncomputable def jobs (n i : Nat) : Ty :=
  let v := first n
  unpack (if i % 8 = 0 then first v else if i % 8 = 1 then first (rest v)
    else if i % 8 = 2 then first (rest (rest v)) else rest (rest (rest v)))

theorem plentiful (h : W.job = jobs) : Rich W := by
  intro i a b c d l m p q k
  let v := link (Coding.ty a) (link (Coding.ty b) (link (Coding.ty c) (Coding.ty d)))
  refine ⟨link v k,Nat.le_of_lt (rest_lt v k),?_⟩
  have e : 8*i%8 = 0 := by omega
  have f : (8*i+1)%8 = 1 := by omega
  have g : (8*i+2)%8 = 2 := by omega
  have j : (8*i+3)%8 = 3 := by omega
  simp [h,jobs,e,f,g,j,v,unpack_ty l,unpack_ty m,unpack_ty p,unpack_ty q]

theorem leaf_s (ok : Rich W) (i : Nat) (a b c d : Ty) :
    Leq W (sPrint (8*i)) (sTy (paint a) (paint b) (paint c) (paint d)) := by
  have low (t) : tier (paint t) < 3 := by rw [paint_tier]; decide
  apply specialize_pair
  intro k
  obtain ⟨n,le,h₀,h₁,h₂,h₃⟩ := ok i _ _ _ _ (low a) (low b) (low c) (low d) k
  refine ⟨n,le,fun q => ?_⟩
  rw [← h₀,← h₁,← h₂,← h₃]
  exact ((read_job W n (8*i) (by omega) q).arrow
    ((read_job W n (8*i+1) (by omega) q).arrow (give_job W n (8*i+2) (by omega) q))).arrow
    (((read_job W n (8*i+3) (by omega) q).arrow (give_job W n (8*i+1) (by omega) q)).arrow
      ((give_two W n (8*i) (8*i+3) (by omega) (by omega) q).arrow
        (read_job W n (8*i+2) (by omega) q)))

theorem leaf_k (ok : Rich W) (i : Nat) (a b : Ty) :
    Leq W (kPrint (8*i)) (kTy (paint a) (paint b)) := by
  have low (t) : tier (paint t) < 3 := by rw [paint_tier]; decide
  apply specialize_pair
  intro k
  obtain ⟨n,le,h₀,h₁,_,_⟩ := ok i _ _ _ _ (low a) (low b) (low a) (low b) k
  refine ⟨n,le,fun q => ?_⟩
  rw [← h₀,← h₁]
  exact (give_job W n (8*i) (by omega) q).arrow
    ((give_job W n (8*i+1) (by omega) q).arrow (read_job W n (8*i) (by omega) q))

end FrontierResearch.Cube.Fan
