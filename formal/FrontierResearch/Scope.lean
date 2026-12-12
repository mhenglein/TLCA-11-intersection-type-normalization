import FrontierResearch.Identity
import OneRedex.Controls

/-! Exact cost of an individual obligation. The function is computed
from the input syntax, without choosing a derivation or a theory. -/
namespace FrontierResearch

theorem bad_types_all (m : Term) : Has bad defaultCtx m (.atom 0) := by
  have eq : Equal bad (.atom 0) (.arr (.atom 0) (.atom 0)) := .given (by simp [bad])
  induction m with
  | var i => exact .var _ _
  | lam b ih =>
    have h : push (.atom 0) defaultCtx = defaultCtx := by funext i; cases i <;> rfl
    exact .conv (.lam (a := .atom 0) (h.symm ▸ ih)) eq.symm
  | app _ _ ih iu => exact .app (.conv ih eq) iu

/-- Even for the single, fixed theory bad, the ordinary side of *one*
marked input can encode any raw strong-normalization question. This
makes no undecidability claim about the map E ↦ Safe E. -/
theorem individual_test (m : Term) :
    Basis 0 .full (profile (probeFn m)) ∧ Marked (profile (probeFn m)) bad ∧
    (AcceptsUnit (profile (probeFn m)) [] ↔ Strong m) := by
  obtain ⟨w,n,mark,_,reflect⟩ := make_probe (E := bad) (m := m) ⟨_,_,bad_types_all m⟩
  refine ⟨(basis_of_normal _ (Nat.le_of_eq w) n).1,mark,?_⟩
  rw [accepts_iff w]
  constructor
  · exact fun t => reflect ((ordinary_iff _).mp t)
  · intro sn
    obtain ⟨_,_,h,_,_⟩ := make_probe (ordinary_complete sn)
    exact ⟨_,_,h.call⟩

theorem probe_strong_iff (m : Term) : Strong (.app (probeFn m) ident) ↔ Strong m := by
  have w := (make_probe (E := bad) (m := m) ⟨_,_,bad_types_all m⟩).1
  exact (ordinary_iff _).symm.trans ((accepts_iff w []).symm.trans (individual_test m).2.2)

end FrontierResearch
