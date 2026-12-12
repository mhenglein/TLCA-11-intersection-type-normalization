import FrontierResearch.Identity
import FrontierResearch.Balanced
import FrontierResearch.Example

namespace FrontierResearch

/-- A concrete failing theory exercises the full test, including the
fixed-output and three-step restrictions. -/
theorem balanced_failure :
    ∃ f, width f = 0 ∧ Normal f ∧ Basis 0 .full (profile f) ∧
      Marked (profile f) balanced ∧ ¬ AcceptsUnit (profile f) [] ∧
      Has balanced defaultCtx (.app f ident) target ∧
      ThreeToId (.app f ident) ∧ ¬ Strong (.app f ident) := by
  obtain ⟨w,nf,mark,short,reflect⟩ := make_probe
    (m := omegaTerm) (E := balanced) ⟨_,_,balanced_typing defaultCtx⟩
  let f := probeFn omegaTerm
  have fail : ¬ Strong (.app f ident) := fun s => not_strong_omega (reflect s)
  refine ⟨f,w,nf,(basis_of_normal f (Nat.le_of_eq w) nf).1,mark,?_,?_,short,fail⟩
  · intro passes
    exact fail ((ordinary_iff _).mp ((accepts_iff w []).mp passes))
  · exact mark.call

/-- L(L(P₀)) represents λz.I. On the left use D = A → A, with
A = o → o. On the right the identity itself has type A. -/
def constantTable : Family := fun E => curry E (curry E (project E 0))

theorem worked_table (E : Theory) :
    Basis 0 .full constantTable ∧ Marked constantTable E ∧ AcceptsUnit constantTable [] := by
  have col (T : Theory) (a : Ty) : constantTable T defaultCtx (.arr a target) :=
    .seed ⟨a,target,rfl,.seed ⟨.atom 0,.atom 0,rfl,.seed rfl⟩⟩
  exact ⟨.bind (.bind (.includeHead (.coord 0 (by decide)))),
    ⟨.arr target target, .unit _ _, col E _⟩,
    ⟨target,target,col [] _,.seed ⟨.atom 0,.atom 0,rfl,.seed rfl⟩⟩⟩

theorem marked_safe_control (E : Theory) :
    ∃ X, Basis 0 .full X ∧ Marked X E ∧ AcceptsUnit X [] :=
  ⟨constantTable, worked_table E⟩

theorem printed_passes : RestrictedTest printed :=
  (restricted_iff printed).mp printed_safe

end FrontierResearch
