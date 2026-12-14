import FrontierResearch.Sound
import OneRedex.Controls

/-! Adding a single instance of idempotence makes the call I δ δ typable. -/
namespace FrontierResearch.ShapeTest

def p := Ty.atom 0
def b := Ty.atom 1
def c := Ty.atom 2
def F := Ty.arr b c
def G := Ty.arr (.meet b b) c
def H := Ty.meet (.arr p p) (.arr F G)
def D := Ty.arr (.meet b (.arr b b)) b
def V := Ty.arr D (.arr D b)
def exampleE : Theory := [(H, .meet H V)]
def idem : Ty × Ty := (b, .meet b b)
def call := Term.app (.app ident d) d

theorem call_reduces : Step call omegaTerm :=
  .left (.beta (.var 0) d)

theorem call_diverges : ¬ Strong call :=
  fun sn => not_strong_omega (sn.inv call_reduces)

theorem typed_call (g : Ctx) : Has (idem :: exampleE) g call b := by
  have eq : Equal (idem :: exampleE) F G := .arr (.given List.mem_cons_self) (.refl _)
  have i : Has (idem :: exampleE) g ident H :=
    .pair (.lam (.var _ _)) (.conv (.lam (.var (push F g) 0)) (.arr (.refl F) eq))
  have v : Has (idem :: exampleE) g ident V :=
    .right (.conv i (.given (List.mem_cons_of_mem _ List.mem_cons_self)))
  have delta : Has (idem :: exampleE) g d D := .lam (.app (.right (.var _ _)) (.left (.var _ _)))
  exact .app (.app v delta) delta

theorem augmented_unsafe : ¬ FiniteSafe (idem :: exampleE) :=
  fun ok => call_diverges ((finite_iff _).mp ok (typed_call (fun _ => p)))

theorem idem_model (v : Nat → Candidate) : Models [idem] v := by
  intro x y e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
  change v 1 = cap (v 1) (v 1)
  cases v 1
  simp [cap, and_self]

theorem idem_safe : FiniteSafe [idem] :=
  (finite_iff _).mpr (idem_model (fun _ => base)).safe

theorem no_model : ¬ ∃ v, Models exampleE v := by
  rintro ⟨v, model⟩
  apply augmented_unsafe
  apply (finite_iff _).mpr
  apply Models.safe (v := v)
  intro x y h
  rcases List.mem_cons.mp h with e | e
  · exact idem_model v (List.mem_singleton.mpr e)
  · exact model e

end FrontierResearch.ShapeTest
