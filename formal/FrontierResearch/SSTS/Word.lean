import FrontierResearch.SSTS.Columns

namespace FrontierResearch.SSTS
open Trace

def Row (R : Rules) (k : Nat) (c : Code) (w : Word) :=
  Checks (runSide R k) c guardLabel ∧
  ∀ (i a : Nat), w[i]? = some a → Checks (runCell R k i) c (sym a)

def Letters (R : Rules) (w : Word) := ∀ a ∈ w, a ∈ alphabet R

theorem next_letters {t : Rule} (ht : t ∈ R)
    (l : Letters R (u ++ t.1.1 :: t.1.2 :: v)) :
    Letters R (u ++ t.2.1 :: t.2.2 :: v) := by
  intro a h
  simp only [List.mem_append,List.mem_cons] at h
  rcases h with h | rfl | rfl | h
  · exact l _ (by simp [h])
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨t,ht,List.mem_cons_self⟩))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨t,ht,by simp⟩))
  · exact l _ (by simp [h])

theorem two_at (w : Word) (p : Nat) (h : p+1 < w.length) :
    ∃ u v a b, w = u ++ a :: b :: v ∧ u.length = p := by
  induction p generalizing w with
  | zero =>
    match w with
    | [] | [_] => simp at h
    | a::b::v => exact ⟨[],v,a,b,rfl,rfl⟩
  | succ p ih =>
    cases w with
    | nil => simp at h
    | cons x w =>
      obtain ⟨u,v,a,b,rfl,hu⟩ := ih w (by simp at h; omega)
      exact ⟨x::u,v,a,b,rfl,by simp [hu]⟩

theorem pair_left (u v : Word) (a b : Nat) :
    (u ++ a :: b :: v)[u.length]? = some a := by simp

theorem pair_right (u v : Word) (a b : Nat) :
    (u ++ a :: b :: v)[u.length+1]? = some b := by simp

theorem elsewhere {i : Nat} (u v : Word) (a b x y : Nat) (hi : i ≠ u.length)
    (hj : i ≠ u.length+1) :
    (u ++ a :: b :: v)[i]? = (u ++ x :: y :: v)[i]? := by
  by_cases h : i < u.length
  · simp [List.getElem?_append_left,h]
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show u.length+2 ≤ i by omega)
    subst i
    rw [Nat.add_assoc]
    simp [List.getElem?_append_right, Nat.add_comm 2 j]

theorem row_move {t : Rule} (ht : t ∈ R) (len : (u ++ t.1.1 :: t.1.2 :: v).length = k+1)
    (l : Letters R (u ++ t.1.1 :: t.1.2 :: v))
    (h : Row R k c (u ++ t.2.1 :: t.2.2 :: v)) :
    ∃ z, Row R k z (u ++ t.1.1 :: t.1.2 :: v) := by
  have mem : Slot.move (motion R t) ∈ ops R :=
    List.mem_append_right _ (List.mem_map_of_mem ht)
  obtain ⟨j,sideOp,op⟩ := run_index mem k
  obtain ⟨e0,e⟩ := edge (R := R) u.length k (by simp at len; omega)
  refine ⟨.move j (u.length+1) c,.move sideOp e0 List.mem_cons_self h.1,?_⟩
  intro i a ha
  by_cases hi : i = u.length
  · subst i
    rw [pair_left] at ha
    cases ha
    exact .move (op _) (e _) (by simp [motion,entries,color])
      (h.2 _ _ (pair_left _ _ _ _))
  by_cases hj : i = u.length+1
  · subst i
    rw [pair_right] at ha
    cases ha
    exact .move (op _) (e _) (by simp [motion,entries,color])
      (h.2 _ _ (pair_right _ _ _ _))
  have letter := l a (List.mem_of_getElem? ha)
  rw [elsewhere u v _ _ t.2.1 t.2.2 hi hj] at ha
  exact .move (op _) (e _) (by simp [motion,entries,color,hi,hj,sym,letter]) (h.2 _ _ ha)

theorem encode_run (h : Steps R w (List.replicate (k+1) 1))
    (len : w.length = k+1) (l : Letters R w) : ∃ c, Row R k c w := by
  generalize hz : List.replicate (k+1) 1 = z at h
  induction h with
  | refl =>
    rw [← hz]
    obtain ⟨j,sideOp,op⟩ := run_index (R := R) (x := .stop finish) (by simp [ops]) k
    refine ⟨.stop j,.stop sideOp List.mem_cons_self,?_⟩
    intro i a ha
    have e : a = 1 := (List.mem_replicate.mp (List.mem_of_getElem? ha)).2
    exact .stop (op _) (by simp [entries,finish,e])
  | cons st _ ih =>
    cases st with
    | @rewrite a b x y u v ht =>
      obtain ⟨c,hc⟩ := ih (by simpa using len) (next_letters ht l) hz
      exact row_move ht len l hc

end FrontierResearch.SSTS
