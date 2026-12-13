import FrontierResearch.SNDiag.Family
import FrontierResearch.Counter.BlocksExit

namespace FrontierResearch.SNDiag
open Counter Counter.Coding Cube Bracket

/-- Every proposed recognizer can be queried on just one well-formed list.
First absorb the printer into Q, then form the prefix of its simulator.
The prefix does not include the numeral yet. -/
theorem conflict (R : Program)
    (models : ∀ Q : Program, ∃ m, Simulates Q m)
    (answers : ∀ t : Tree, Accept R (theory ((Suffix.diagonal t).code 0)) ↔
      ¬ FiniteSafe ((Suffix.diagonal t).code 0)) : False := by
  obtain ⟨f,hf,code⟩ := Suffix.printer
  obtain ⟨Q,run⟩ := precompose hf R
  obtain ⟨m,h⟩ := models Q
  let t := translate m
  have e := run (Suffix.header t)
  have a := exact_family h (Suffix.header t)
  rw [junction] at a
  rw [code t,answers,a] at e
  have no : ¬ Accept Q (Suffix.header t) := fun yes => (e.mp yes) yes
  exact no (e.mpr no)

end FrontierResearch.SNDiag
