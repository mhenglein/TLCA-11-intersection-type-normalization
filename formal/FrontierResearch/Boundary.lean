import OneRedex

/-! Both structural assumptions in the two-step theorem matter. The
counterexamples are closed. No typing assumption enters the lower bound. -/
namespace FrontierResearch.Boundary

def discard := Term.lam ident
def reuse := Term.lam (.app (.var 0) (.app (.app (.app (.var 0) (.var 0)) d) d))
def alreadyLoops := Term.lam (.app discard omegaTerm)

private theorem normal_discard : Normal discard := by
  intro _ st
  cases st with
  | lam s => exact normal_ident _ s

private theorem normal_reuse : Normal reuse := by
  intro _ step
  cases step with
  | lam s => cases s with
    | left k => cases k
    | right k => cases k with
      | right z => exact normal_d _ z
      | left j => cases j with
        | right z => exact normal_d _ z
        | left w => cases w with
          | left h | right h => cases h

private theorem hidden : ¬ Strong (.app discard omegaTerm) := by
  have repeats : Step (.app discard omegaTerm) (.app discard omegaTerm) := .right loop
  exact fun sn => Strong.no_loop sn repeats

/-- With I fixed, dropping normality of F allows a two-step exit. -/
theorem nonnormal_head :
    width alreadyLoops = 0 ∧ ¬ Normal alreadyLoops ∧
    WithinTwo (.app alreadyLoops ident) ∧ ¬ Strong (.app alreadyLoops ident) := by
  have first : Step (.app alreadyLoops ident) (.app discard omegaTerm) :=
    .beta (.app discard omegaTerm) ident
  exact ⟨rfl,fun nf => nf _ (.lam (.right loop)),
    .inr ⟨_,first,.inr ⟨_,.beta ident omegaTerm,normal_ident⟩⟩,
    fun sn => hidden (sn.inv first)⟩

/-- F = λz.z (z z δ δ), K = λu.I. Both are normal.
F K → K (K K δ δ) → I, but the hidden argument reduces to δ δ. -/
theorem different_argument :
    width reuse = 0 ∧ width discard = 0 ∧ Normal reuse ∧ Normal discard ∧
    WithinTwo (.app reuse discard) ∧ ¬ Strong (.app reuse discard) := by
  let v := Term.app (.app (.app discard discard) d) d
  have first : Step (.app reuse discard) (.app discard v) :=
    .beta (.app (.var 0) (.app (.app (.app (.var 0) (.var 0)) d) d)) discard
  have a : Step v (.app (.app ident d) d) := .left (.left (.beta ident discard))
  have b : Step (.app (.app ident d) d) omegaTerm := .left (.beta (.var 0) d)
  exact ⟨rfl,rfl,normal_reuse,normal_discard,
    .inr ⟨_,first,.inr ⟨_,.beta ident v,normal_ident⟩⟩,
    fun sn => hidden (((sn.inv first).inv (.right a)).inv (.right b))⟩

end FrontierResearch.Boundary
