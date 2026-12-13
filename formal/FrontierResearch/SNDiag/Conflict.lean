import FrontierResearch.SNDiag.Family
import FrontierResearch.Choices.Test
import FrontierResearch.Counter.BlocksExit

namespace FrontierResearch.SNDiag
open Counter Counter.Coding Cube Bracket

theorem simulation (Q : Program) : ∃ m, Simulates Q m :=
  of_test ⟨_,Choices.primitive Q,Choices.exact_test Q⟩

/-- For each fixed program a primitive recursive map into valid lists
preserves acceptance as safety. Negating both sides gives the reduction
from nonacceptance to unsafety. -/
theorem reduction (Q : Program) :
    ∃ f, Prim f ∧ ∀ n, ∃ E : Theory,
      f (input n) = theory E ∧ (FiniteSafe E ↔ Accept Q n) := by
  obtain ⟨m,h⟩ := simulation Q
  obtain ⟨f,p,e⟩ := family_code m
  exact ⟨f,p,fun n => ⟨family m n,e n,exact_family h n⟩⟩

/-- Every proposed recognizer can be queried on just one well-formed list.
First absorb the printer into Q, then form the prefix of its simulator.
The prefix does not include the numeral yet. -/
theorem conflict (R : Program)
    (answers : ∀ t : Tree, Accept R (theory ((Suffix.diagonal t).code 0)) ↔
      ¬ FiniteSafe ((Suffix.diagonal t).code 0)) : False := by
  obtain ⟨f,hf,code⟩ := Suffix.printer
  obtain ⟨Q,run⟩ := precompose hf R
  obtain ⟨m,h⟩ := simulation Q
  let t := translate m
  have e := run (Suffix.header t)
  have a := exact_family h (Suffix.header t)
  rw [junction] at a
  rw [code t,answers,a] at e
  have no : ¬ Accept Q (Suffix.header t) := fun yes => (e.mp yes) yes
  exact no (e.mpr no)

theorem no_tree_recognizer :
    ¬ ∃ R : Program, ∀ t : Tree,
      Accept R (theory (t.code 0)) ↔ ¬ FiniteSafe (t.code 0) := by
  rintro ⟨R,h⟩
  exact conflict R (fun t => h (Suffix.diagonal t))

/-- Q017. No assumptions on invalid codes, rejected inputs or run length. -/
theorem no_unsafe_recognizer :
    ¬ ∃ R : Program, ∀ E : Theory,
      Accept R (theory E) ↔ ¬ FiniteSafe E := by
  rintro ⟨R,h⟩
  exact no_tree_recognizer ⟨R,fun t => h (t.code 0)⟩

/-- Any sound program misses an unsafe paired tree, even when it may
search every possible subject under the same equations. -/
theorem missed {R : Program} (sound : ∀ E, Accept R (theory E) → ¬ FiniteSafe E) :
    ∃ t : Tree, ¬ FiniteSafe (t.code 0) ∧ ¬ Accept R (theory (t.code 0)) := by
  apply Classical.byContradiction
  intro all
  apply no_tree_recognizer
  refine ⟨R,fun t => ⟨sound _,fun h => ?_⟩⟩
  exact Classical.byContradiction (fun k => all ⟨t,h,k⟩)

end FrontierResearch.SNDiag
