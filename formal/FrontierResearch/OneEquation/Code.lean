import FrontierResearch.OneEquation.Pack
import FrontierResearch.Counter.TypeCode

namespace FrontierResearch.OneEquation

open Counter Counter.Coding

/-! Effective coding for the one-equation construction.

The right fold in `pack` is the same fold exposed by the generic coding
lemmas.  Each `combine` step only uses projections of the two input pairs,
then rebuilds arrows and a meet from their type codes.
-/

theorem packed {S : Type} {v : S → Regs} {l : S → Theory}
    (hl : Can v (fun s => theory (l s))) :
    Can v (fun s => theory [pack (l s)]) := by
  let c : Ty × Ty → Nat := fun p => link (ty p.1) (ty p.2)
  have h := Counter.Coding.fold_right (v := v) (c := c) (d := c)
    (l := l) (z := fun _ : S => (.atom 0, .atom 0))
    (fun _ p q => combine p q) hl (Can.lit _) ?_
  · exact (h.pair (Can.lit 0)).ext (fun s => by simp only [c, theory, seq, pack])
  intro T w π x a e hx ha
  have hx₁ : Can w (fun t => ty (x t).1) := Can.left hx
  have hx₂ : Can w (fun t => ty (x t).2) := Can.right hx
  have ha₁ : Can w (fun t => ty (a t).1) := Can.left ha
  have ha₂ : Can w (fun t => ty (a t).2) := Can.right ha
  have first : Can w (fun t => ty (row (x t).1 (a t).1 (x t).1 (a t).1)) := by
    exact Can.meet
      (Can.arr (Can.arr hx₁ (Can.arr ha₁ hx₁)) hx₁)
      (Can.arr (Can.arr hx₁ (Can.arr ha₁ ha₁)) ha₁)
  have second : Can w (fun t => ty (row (x t).1 (a t).1 (x t).2 (a t).2)) := by
    exact Can.meet
      (Can.arr (Can.arr hx₁ (Can.arr ha₁ hx₁)) hx₂)
      (Can.arr (Can.arr hx₁ (Can.arr ha₁ ha₁)) ha₂)
  exact first.pair second

theorem printer :
    ∃ f, Prim f ∧ ∀ E : Theory, f (input (theory E)) = theory [pack E] := by
  obtain ⟨f, hf, h⟩ := packed (v := fun E : Theory => input (theory E))
    (l := fun E => E) ⟨_, .arg 0, fun _ => rfl⟩
  exact ⟨f, hf, h⟩

end FrontierResearch.OneEquation
