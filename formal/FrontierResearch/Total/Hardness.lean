import FrontierResearch.Total.Calls
import FrontierResearch.Total.Simulation
import FrontierResearch.Total.Encode
import FrontierResearch.Bracket.Typing
import FrontierResearch.Fan.Safety

namespace FrontierResearch.Total
open Bracket Cube Counter SNDiag

theorem all_iff (t : Tree) :
    FiniteSafe (rules t) ↔ ∀ n, Strong (.app t.term (translate (num n)).term) :=
  ⟨calls t,all_safe t⟩

/-- First print the parameter. Only the subject needs to vary for the
second argument. Neither the list nor its code depends on n or k. -/
def instanceOf (m : Term) (p : Nat) := rules (translate (.app m (num p)))

theorem instance_iff (hm : width m = 0) (p : Nat) :
    FiniteSafe (instanceOf m p) ↔ ∀ n, Strong (.app (.app m (num p)) (num n)) := by
  have hp : width (.app m (num p)) = 0 := by rw [width,hm,num_closed]; rfl
  exact (all_iff _).trans (forall_congr' fun n => preserves_application hp (num_closed n))

/-- A single explicit convention for the numerical hierarchy. The primitive
matrix receives k at 0, the pair (p,n) at 1 and zeros everywhere else. -/
def PiTwo (A : Nat → Prop) :=
  ∃ b, Prim b ∧ ∀ p, A p ↔ ∀ n, ∃ k, b (args (input 0) (link p n) k) = 0

def language (x : Nat) := ∃ E : Theory, Coding.theory E = x ∧ FiniteSafe E

/-- The reduction is primitive recursive and always produces a genuine list. -/
theorem reduction (A : Nat → Prop) (h : PiTwo A) :
    ∃ f, Prim f ∧ ∀ p, ∃ E : Theory, f (input p) = Coding.theory E ∧ (FiniteSafe E ↔ A p) := by
  obtain ⟨b,hb,spec⟩ := h
  obtain ⟨m,hm,search⟩ := binary_test hb
  obtain ⟨f,hf,code⟩ := encode m
  exact ⟨f,hf,fun p => ⟨instanceOf m p,code p,
    (instance_iff hm p).trans ((forall_congr' (search p)).trans (spec p).symm)⟩⟩

theorem hard (A : Nat → Prop) (h : PiTwo A) :
    ∃ f, Prim f ∧ ∀ p, A p ↔ language (f (input p)) := by
  obtain ⟨f,hf,k⟩ := reduction A h
  refine ⟨f,hf,fun p => ?_⟩
  obtain ⟨E,code,e⟩ := k p
  constructor
  · exact fun a => ⟨E,code.symm,e.mpr a⟩
  · rintro ⟨F,out,s⟩
    have eq := Coding.theory_inj F E (out.trans code)
    exact e.mp (eq ▸ s)

/-- The version using finite acceptance rather than a primitive predicate. -/
theorem sections (P : Program) :
    ∃ f, Prim f ∧ ∀ p, ∃ E : Theory,
      f (input p) = Coding.theory E ∧ (FiniteSafe E ↔ ∀ n, Accept P (link p n)) :=
  reduction _ ⟨_,Choices.primitive P,fun p => forall_congr' fun n =>
    Choices.exact_test P (link p n)⟩

end FrontierResearch.Total
