import FrontierResearch.Counter.Compile
import FrontierResearch.Counter.BlocksExit

namespace FrontierResearch.Counter

open Coding

/-- Even the diagonal family alone suffices. Nothing is assumed about
malformed inputs, or about the other theories in the range of the compiler. -/
theorem impossible (R : Program)
    (spec : ∀ P : Program, Accept R (theory (reduce P (program P))) ↔
      FiniteSafe (reduce P (program P))) : False := by
  obtain ⟨f,hf,code⟩ := diagonal
  obtain ⟨Q,run⟩ := precompose hf R
  have h := run (program Q)
  rw [code Q,spec Q,safe_iff] at h
  have no : ¬ Accept Q (program Q) := fun yes => (h.mp yes) yes
  exact no (h.mpr no)

/-- A positive answer cannot even be recognized on the promised syntax. -/
theorem no_singleton_recognizer :
    ¬ ∃ R : Program, ∀ E : Theory, E.length = 1 →
      (Accept R (theory E) ↔ FiniteSafe E) := by
  rintro ⟨R,h⟩
  exact impossible R (fun P => h _ (singleton P (program P)))

theorem no_recognizer :
    ¬ ∃ R : Program, ∀ E : Theory, Accept R (theory E) ↔ FiniteSafe E := by
  rintro ⟨R,h⟩
  exact no_singleton_recognizer ⟨R,fun E _ => h E⟩

/-- Any decision algorithm would in particular recognize its yes set. -/
theorem no_decider :
    ¬ ∃ (yes no : Program), ∀ E : Theory, E.length = 1 →
      (Accept yes (theory E) ↔ FiniteSafe E) ∧
      (Accept no (theory E) ↔ ¬ FiniteSafe E) := by
  rintro ⟨yes,_,h⟩
  exact no_singleton_recognizer ⟨yes,fun E he => (h E he).1⟩

end FrontierResearch.Counter
