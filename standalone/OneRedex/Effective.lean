import OneRedex.Certificates
import OneRedex.Depth
import OneRedex.Controls

namespace FrontierResearch.Effective

structure Packet where
  ctx : List Ty
  subject : Term
  result : Ty
  tree : Derivation

def valid (E : Theory) (p : Packet) : Bool :=
  decide (width p.subject ≤ p.ctx.length) &&
  p.tree.check E (lookup p.ctx) p.subject p.result

/-- Invalid evidence imposes no obligation. Otherwise test all reduction paths. -/
def test (E : Theory) (p : Packet) (k : Nat) : Bool :=
  !valid E p || stops k p.subject

theorem finite_test_iff (E : Theory) :
    FiniteSafe E ↔ ∀ p : Packet, ∃ k : Nat, test E p k = true := by
  constructor
  · intro safe p
    by_cases h : valid E p = true
    · have v := h
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
      obtain ⟨k,hk⟩ := strong_iff.mp (safe _ _ _ v.1 (p.tree.sound v.2))
      exact ⟨k,by simp [test,hk]⟩
    · exact ⟨0,by simp [test,h]⟩
  · intro all xs m a w t
    obtain ⟨d,hd⟩ := derivation_iff.mp t
    obtain ⟨k,hk⟩ := all ⟨xs,m,a,d⟩
    exact strong_iff.mpr ⟨k,by simpa [test,valid,w,hd] using hk⟩

def o := Ty.atom 0

def deltaProof : Derivation := .lam (.app o (.conv o .var .given) .var)

def omegaPacket : Packet :=
  ⟨[],omegaTerm,o,.app o deltaProof (.conv (.arr o o) deltaProof (.symm .given))⟩

/-- Check both conversions on the same subject. Removing the equation rejects it. -/
theorem loop_control :
    valid bad omegaPacket = true ∧ valid [] omegaPacket = false ∧
    ∀ k, test bad omegaPacket k = false := by
  refine ⟨by decide, by decide, fun k => ?_⟩
  have h : stops k omegaTerm ≠ true := fun hk => not_strong_omega (strong_iff.mpr ⟨k,hk⟩)
  rw [test, show valid bad omegaPacket = true by decide]
  change stops k omegaTerm = false
  exact Bool.eq_false_iff.mpr h

/-- A discarded loop, a binder, two distinct contraction sites and malformed trees. -/
theorem finite_controls :
    valid [] ⟨[o],.var 0,o,.var⟩ = true ∧
    valid [] ⟨[],.var 0,o,.var⟩ = false ∧
    valid [] ⟨[o],.var 0,.meet o (.arr o o),.pair .var (.lam .var)⟩ = false ∧
    valid [] ⟨[],ident,.arr o o,.lam .var⟩ = true ∧
    stops 0 ident = false ∧ stops 1 ident = true ∧
    stops 1 (.lam (.app ident ident)) = false ∧
    stops 2 (.lam (.app ident ident)) = true ∧
    next (.app (.lam ident) omegaTerm) = [ident,.app (.lam ident) omegaTerm] ∧
    next (.app omegaTerm omegaTerm) = [.app omegaTerm omegaTerm,.app omegaTerm omegaTerm] := by
  decide

end FrontierResearch.Effective
