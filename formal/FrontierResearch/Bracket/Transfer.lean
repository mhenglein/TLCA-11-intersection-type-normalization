import FrontierResearch.Bracket.Typing

namespace FrontierResearch.Bracket
open Cube

theorem preserves (h : Strong m) : Strong (compile m).term := by
  obtain ⟨_,_,p⟩ := ordinary_complete h
  exact empty_safe (compiled p)

theorem exact_sn (m : Term) : Strong (compile m).term ↔ Strong m :=
  ⟨strong_of_steps (compile_steps _),preserves⟩

theorem closed_iff (h : width m = 0) :
    Strong (translate m).term ↔ Strong m := by
  rw [closed h]
  exact exact_sn m

theorem reduction (h : width m = 0) (i : Nat) :
    FiniteSafe ((translate m).code i) ↔ Strong m :=
  ((translate m).safe_iff i).trans (closed_iff h)

theorem preserves_application (x : width m = 0) (y : width u = 0) :
    Strong (.app (translate m).term (translate u).term) ↔ Strong (.app m u) := by
  rw [closed x,closed y]
  exact exact_sn (.app m u)

theorem controls :
    Has [] defaultCtx (translate d).term (.arr (.meet (.atom 0) (.arr (.atom 0) (.atom 1))) (.atom 1)) ∧
    FiniteSafe ((translate d).code 0) ∧
    ¬ FiniteSafe ((translate (.app (.lam ident) omegaTerm)).code 0) := by
  let a := Ty.meet (.atom 0) (.arr (.atom 0) (.atom 1))
  have z : Has [] (push a defaultCtx) (.var 0) a := .var _ _
  have t : Has [] defaultCtx d (.arr a (.atom 1)) := .lam (.app (.right z) (.left z))
  refine ⟨?_,(reduction (m := d) rfl _).mpr (empty_safe t),?_⟩
  · rw [closed (m := d) rfl]; exact compiled t
  · intro h
    have sn := (reduction (m := .app (.lam ident) omegaTerm) rfl _).mp h
    exact Strong.no_loop sn (.right loop)

end FrontierResearch.Bracket
