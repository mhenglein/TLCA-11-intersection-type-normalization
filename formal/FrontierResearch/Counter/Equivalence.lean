import FrontierResearch.Counter.Spend

namespace FrontierResearch.Counter
open Trace hiding n

variable {P : Program} {xs : Bank} {p q r t i j : Nat} {c : Code}

theorem has_edge (P : Program) (n : Nat) (e : Edge) (h : e ∈ P) :
    ∃ i, Fixed P n i (instruction (symbols P) e) :=
  located _ (List.mem_append_right _ (List.mem_map_of_mem h))

theorem encode (run : Runs P p s) (ok : allowed P xs)
    (eq : s = counts xs) : ∃ c, Scene P p xs c := by
  induction run generalizing xs with
  | done =>
    obtain ⟨i,t⟩ := located xs.length (P := P) (x := halt (symbols P)) (by simp [slots])
    exact ⟨.stop i,(scene_stop ok t).mpr rfl⟩
  | @step p o r q s h en _ ih =>
    subst s
    obtain ⟨i,t⟩ := has_edge P xs.length _ h
    cases o with
    | inc =>
      obtain ⟨c,w⟩ := ih (allowed_add ok h) (counts_inc xs r).symm
      exact ⟨.grow i c,(scene_grow ok t).mpr ⟨rfl,w⟩⟩
    | dec =>
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.count_pos_iff.mp
        (show 0 < xs.count (r+1) from en))
      obtain ⟨c,w⟩ := ih (allowed_set ok j) (counts_dec hj).symm
      exact ⟨.move i j c,spend_in ok hj t w⟩
    | zero =>
      obtain ⟨j,m⟩ := located xs.length (P := P) (x := .mark 0) (by simp [slots])
      obtain ⟨c,w⟩ := ih ok (counts_zero xs r)
      exact ⟨.move i j c,zero_in ok en t m w⟩

theorem decode (ok : allowed P xs) (s : Scene P p xs c) : Runs P p (counts xs) := by
  induction c generalizing p xs with
  | stop i =>
    have a := s.1
    cases a with
    | stop op _ =>
      obtain ⟨h,t⟩ := fixed op (by simp)
      simp [slots] at h
      rcases h with e | ⟨a,o,r,q,_,e⟩
      · rw [e] at t
        rw [(scene_stop ok t).mp s]
        exact .done
      · cases o <;> simp [instruction,grow,dropUnit,testZero] at e
  | grow i c ih =>
    have a := s.1
    cases a with
    | grow op _ _ =>
      obtain ⟨h,t⟩ := fixed op (by simp)
      simp [slots,halt] at h
      obtain ⟨a,o,r,q,mem,e⟩ := h
      rw [← e] at t
      cases o with
      | inc =>
        obtain ⟨rfl,k⟩ := (scene_grow ok t).mp s
        exact .step mem trivial (by rw [← counts_inc]; exact ih (allowed_add ok mem) k)
      | dec | zero => simp [instruction,dropUnit,testZero] at e
  | move i j c ih =>
    have a := s.1
    cases a with
    | move op _ _ _ =>
      obtain ⟨h,t⟩ := fixed op (by simp)
      simp [slots,halt] at h
      obtain ⟨a,o,r,q,mem,e⟩ := h
      rw [← e] at t
      cases o with
      | inc => simp [instruction,grow] at e
      | zero =>
        obtain ⟨rfl,z,k⟩ := zero_out t s
        exact .step mem z (by rw [counts_zero]; exact ih ok k)
      | dec =>
        obtain ⟨rfl,ix,k⟩ := spend_out t s
        exact .step mem (List.count_pos_iff.mpr (List.mem_of_getElem? ix))
          (by rw [← counts_dec ix]; exact ih (allowed_set ok j) k)

theorem accepts_iff (P : Program) (p : Nat) :
    Accepts (table P p) ↔ Runs P p (input 0) := by
  have e : input 0 = counts [] := by funext i; simp [counts,input]
  have ok : allowed P [] := by simp [allowed]
  rw [accepts_start,e]
  exact ⟨fun ⟨_,h⟩ => decode ok h,fun run => encode run ok rfl⟩

def reduce (P : Program) (n : Nat) := equations (diagonalTable P n)

theorem accept_table (P : Program) (n : Nat) : Accepts (diagonalTable P n) ↔ Accept P n := by
  rw [diagonalTable,accepts_iff,boot_iff _ _ _ _ (Nat.le_refl _),Nat.zero_add]

theorem safe_iff (P : Program) (n : Nat) : FiniteSafe (reduce P n) ↔ ¬ Accept P n := by
  have covered : Probe.Covered (diagonalTable P n) := cov _ _
  rw [finite_iff,reduce,Probe.safe_iff_no_program covered,accept_table]

theorem singleton (P : Program) (n : Nat) : (reduce P n).length = 1 := rfl

end FrontierResearch.Counter
