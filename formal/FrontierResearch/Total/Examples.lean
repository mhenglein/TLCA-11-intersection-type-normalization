import FrontierResearch.Total.Hardness

namespace FrontierResearch.Total
open Counter SNDiag Cube

/-- At parameter 0 every input succeeds. Each positive parameter p
removes just input p-1. Everywhere else the only witness is k=n. -/
def trial (s : Regs) :=
  if first (s 1) = rest (s 1) + 1 then 1 else if s 0 = rest (s 1) then 0 else 1

theorem trial_prim : Prim trial :=
  (Prim.arg 1).fst.eq (Prim.arg 1).snd.succ (.lit 1)
    ((Prim.arg 0).eq (Prim.arg 1).snd (.lit 0) (.lit 1))

theorem trial_iff (p n k : Nat) :
    succeeds trial (link p n) k ↔ p ≠ n+1 ∧ k = n := by
  simp [succeeds,trial,args]
  split <;> simp_all

theorem unbounded : (∀ n, ∃ k, succeeds trial (link 0 n) k) ∧
    ¬ ∃ d, ∀ n, ∃ k, k ≤ d ∧ succeeds trial (link 0 n) k := by
  refine ⟨fun n => ⟨n,(trial_iff _ _ _).mpr ⟨by omega,rfl⟩⟩,?_⟩
  rintro ⟨d,h⟩
  obtain ⟨k,le,e⟩ := h (d+1)
  have := ((trial_iff _ _ _).mp e).2
  omega

/-- A genuine alternating family, with no change of program between the
two negative controls and the total one. Two successful calls can conceal
a failure on the next input. -/
theorem examples :
    ∃ m, width m = 0 ∧ FiniteSafe (instanceOf m 0) ∧
      ¬ FiniteSafe (instanceOf m 1) ∧ ¬ FiniteSafe (instanceOf m 3) ∧
      ∀ p n, Strong (.app (.app m (num p)) (num n)) ↔ p ≠ n+1 := by
  obtain ⟨m,hm,h⟩ := binary_test trial_prim
  have behavior (p n) : Strong (.app (.app m (num p)) (num n)) ↔ p ≠ n+1 := by
    rw [h]
    simp only [trial_iff]
    exact ⟨fun ⟨_,z,_⟩ => z,fun z => ⟨n,z,rfl⟩⟩
  have bad (n) (s : FiniteSafe (instanceOf m (n+1))) : False :=
    (behavior _ n).mp ((instance_iff hm _).mp s n) rfl
  exact ⟨m,hm,(instance_iff hm 0).mpr (fun n => (behavior _ _).mpr (by omega)),
    bad 0,bad 2,behavior⟩

end FrontierResearch.Total
