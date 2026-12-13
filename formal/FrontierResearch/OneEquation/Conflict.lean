import FrontierResearch.OneEquation.Code
import FrontierResearch.OneEquation.Tree
import FrontierResearch.SNDiag.Conflict

namespace FrontierResearch.OneEquation
open Counter Counter.Coding Cube

/-- Even correct answers just on these actual one-equation outputs
would produce a recognizer for all paired S,K trees. -/
theorem no_packed_recognizer :
    ¬ ∃ R : Program, ∀ t : Tree,
      Accept R (theory [pack (t.code 0)]) ↔ ¬ FiniteSafe [pack (t.code 0)] := by
  rintro ⟨R, answer⟩
  obtain ⟨f, hf, code⟩ := printer
  obtain ⟨Q, run⟩ := precompose hf R
  apply SNDiag.no_tree_recognizer
  refine ⟨Q, fun t => ?_⟩
  rw [run, code, answer, tree_iff]

/-- Q021. No constraints on invalid codes or lists of any other length. -/
theorem no_unsafe_singleton_recognizer :
    ¬ ∃ R : Program, ∀ E : Theory, E.length = 1 →
      (Accept R (theory E) ↔ ¬ FiniteSafe E) := by
  rintro ⟨R, answer⟩
  exact no_packed_recognizer ⟨R, fun _ => answer _ rfl⟩

/-- Every sound attempt misses an unsafe singleton from the printed family. -/
theorem missed {R : Program}
    (sound : ∀ E : Theory, E.length = 1 → Accept R (theory E) → ¬ FiniteSafe E) :
    ∃ t : Tree, ¬ FiniteSafe [pack (t.code 0)] ∧ ¬ Accept R (theory [pack (t.code 0)]) := by
  apply Classical.byContradiction
  intro none
  apply no_packed_recognizer
  refine ⟨R, fun t => ⟨sound _ rfl, fun h => ?_⟩⟩
  exact Classical.byContradiction fun k => none ⟨t,h,k⟩

end FrontierResearch.OneEquation
