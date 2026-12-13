import FrontierResearch.Degree.Check
import FrontierResearch.Counter.Compile
import FrontierResearch.Counter.Controls

namespace FrontierResearch.Degree
open Trace hiding n
open Counter

def test (E : Theory) (c : Code) : Bool := member E && !accepts (parse E) c

theorem universal (E : Theory) :
    member E = true ∧ FiniteSafe E ↔ ∀ c, test E c = true := by
  have h (hE : member E = true) :
      FiniteSafe E ↔ ¬ ∃ c, accepts (parse E) c = true := by
    obtain ⟨s,rfl,cov⟩ := (image E).mp hE
    rw [roundtrip,accepts_iff,finite_iff,Probe.safe_iff_no_program cov]
  simp only [test,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨m,s⟩ c
    exact ⟨m,Bool.eq_false_iff.mpr (fun a => (h m).mp s ⟨c,a⟩)⟩
  · intro all
    have m := (all (.stop 0)).1
    refine ⟨m,(h m).mpr ?_⟩
    rintro ⟨c,w⟩; exact Bool.eq_false_iff.mp (all c).2 w

theorem in_class (P : Program) (n : Nat) : member (reduce P n) = true :=
  (image _).mpr ⟨diagonalTable P n,rfl,cov _ _⟩

/-- For each register-recognizable language, a primitive recursive reduction
of its complement to safety inside the recognizable syntax. -/
theorem hard (L : Nat → Prop) (h : ∃ P, ∀ n, Accept P n ↔ L n) :
    ∃ f : Regs → Nat, Prim f ∧ ∀ n, ∃ E : Theory,
      f (input n) = Coding.theory E ∧ E.length = 1 ∧ member E = true ∧
      (FiniteSafe E ↔ ¬ L n) := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨f,hf,out⟩ := Coding.fixed P
  refine ⟨f,hf,fun n => ⟨reduce P n,out n,singleton P n,in_class _ _,?_⟩⟩
  rw [safe_iff,hP]

def ready : Instance := ⟨[.stop (0,[0])],((0,0),[(0,0)])⟩

theorem controls :
    member [] = false ∧ member [(.atom 0,.atom 1)] = false ∧
    member (equations exampleTable) = false ∧
    accepts exampleTable exampleCode = true ∧
    member (equations ready) = true ∧ test (equations ready) (.stop 1) = false ∧
    (∀ c, test (equations splitTable) c = true) ∧
    member (reduce twice 1) = true ∧ member (reduce twice 2) = true := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,in_class _ _,in_class _ _⟩
  exact (universal _).mp ⟨by decide,(finite_iff _).mpr Probe.split_safe⟩

end FrontierResearch.Degree
