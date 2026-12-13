import FrontierResearch.Extract.Equivalence
import FrontierResearch.Trace.Run

namespace FrontierResearch

open Trace

/-! A cycle witness is enough to refute safety.  For covered trace tables,
the extraction theorem gives the converse in a particularly strong form:
the witness can be chosen to reduce to `omegaTerm` itself. -/

def ReachesOmega (E : Theory) : Prop :=
  ∃ (g : Ctx) (m : Term) (a : Ty), Has E g m a ∧ Steps m omegaTerm

def ReachesCycle (E : Theory) : Prop :=
  ∃ (g : Ctx) (m : Term) (a : Ty) (n p : Term),
    Has E g m a ∧ Steps m n ∧ Step n p ∧ Steps p n

theorem Strong.no_cycle (h : Strong m) :
    ∀ {n}, Step m n → Steps n m → False := by
  induction h with
  | intro x _ ih =>
    intro y xy back
    cases back with
    | refl =>
        exact ih _ xy xy (.refl _)
    | cons yz rest =>
        exact ih y xy yz (rest.trans (.cons xy (.refl _)))

theorem reaches_cycle_unsafe (h : ReachesCycle E) : ¬ Safe E := by
  rintro safe
  obtain ⟨g,m,a,n,p,typed,reach,step,back⟩ := h
  have hm : Strong m := safe typed
  have hn : Strong n := strong_of_steps reach hm
  exact Strong.no_cycle hn step back

theorem reaches_omega_unsafe (h : ReachesOmega E) : ¬ Safe E := by
  rintro safe
  obtain ⟨g,m,a,typed,reach⟩ := h
  exact not_strong_omega (strong_of_steps reach (safe typed))

theorem reaches_omega_cycle (h : ReachesOmega E) : ReachesCycle E := by
  obtain ⟨g,m,a,typed,reach⟩ := h
  exact ⟨g,m,a,omegaTerm,omegaTerm,typed,reach,loop,.refl _⟩

theorem accepted_reaches_omega (h : Accepts s) : ReachesOmega (equations s) := by
  obtain ⟨c,hc⟩ := h
  have e : Equal (equations s) (T s) (.meet (T s) (U s)) := .given List.mem_cons_self
  have u : Has (equations s) defaultCtx (program s c) (U s) :=
    .right (.conv (program_typed hc) e)
  have v : Has (equations s) defaultCtx (result s c) (.meet n (.arr n n)) :=
    .app (call_typed s.slots u) ident_typed
  have r : Steps (result s c) d := by
    have h₀ := hc s.goal.1 List.mem_cons_self
    exact ((supply s.slots (.lam (term c))).under_app (.refl ident)).trans
      (.cons (contract _ _ ident) h₀.run)
  refine ⟨defaultCtx, .app (result s c) (result s c), n, ?_, ?_⟩
  · exact .app (.right v) (.left v)
  · simpa [omegaTerm] using r.under_app r

theorem unsafe_covered_reaches_omega (cov : Probe.Covered s)
    (h : ¬ Safe (equations s)) : ReachesOmega (equations s) := by
  have no : ¬ ¬ Accepts s := by
    intro reject
    exact h ((Probe.safe_iff_no_program cov).mpr reject)
  exact accepted_reaches_omega (Classical.byContradiction no)

theorem covered_unsafe_cycle_iff (cov : Probe.Covered s) :
    ¬ Safe (equations s) ↔ ReachesCycle (equations s) := by
  constructor
  · intro bad
    exact reaches_omega_cycle (unsafe_covered_reaches_omega cov bad)
  · exact reaches_cycle_unsafe

theorem covered_unsafe_omega_iff (cov : Probe.Covered s) :
    ¬ Safe (equations s) ↔ ReachesOmega (equations s) := by
  constructor
  · exact unsafe_covered_reaches_omega cov
  · exact reaches_omega_unsafe

end FrontierResearch
