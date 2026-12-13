import FrontierResearch.SSTS.Reduction

namespace FrontierResearch.SSTS

def direct : Rules := [((0,0),(1,1))]
def chain : Rules := [((0,0),(1,2)), ((2,0),(1,1))]

theorem direct_source : SSTS01 direct :=
  ⟨1,.cons (.rewrite [] [] (a := 0) (b := 0) (c := 1) (d := 1) List.mem_cons_self) .refl⟩

theorem chain_source : SSTS01 chain := by
  refine ⟨2,?_⟩
  have h : Step chain [0,0,0] [1,2,0] :=
    .rewrite [] [0] (a := 0) (b := 0) (c := 1) (d := 2) List.mem_cons_self
  have k : Step chain [1,2,0] [1,1,1] :=
    .rewrite [1] [] (a := 2) (b := 0) (c := 1) (d := 1) (by simp [chain])
  exact .cons h (.cons k .refl)

theorem no_left_zero (h : ∀ t ∈ R, t.1.1 ≠ 0) : ¬ SSTS01 R := by
  rintro ⟨k,steps⟩
  generalize hx : List.replicate (k+1) 0 = x at steps
  generalize hy : List.replicate (k+1) 1 = y at steps
  cases steps with
  | refl =>
    have e := hx.trans hy.symm
    simp [List.replicate_succ] at e
  | cons st _ =>
    cases st with
    | @rewrite a b p q u v mem =>
      have ha : a ∈ List.replicate (k+1) 0 := by rw [hx]; simp
      exact h _ mem (List.mem_replicate.mp ha).2

theorem controls :
    Safe (reduce []) ∧ Safe (reduce [((2,0),(1,1))]) ∧
    ¬ FiniteSafe (reduce direct) ∧ ¬ FiniteSafe (reduce chain) :=
  ⟨(safe_iff _).mpr (no_left_zero (by simp)),
   (safe_iff _).mpr (no_left_zero (by simp)),
   (reduction _).mp direct_source, (reduction _).mp chain_source⟩

end FrontierResearch.SSTS
