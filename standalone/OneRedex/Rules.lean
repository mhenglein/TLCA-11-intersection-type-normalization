import OneRedex.Terms

/-! System D with conversion by the congruence of a list of fixed equations.
A total environment supplies default types beyond any finite set of variables.
The finite-context theorem below checks that this convention makes no difference. -/
namespace FrontierResearch

inductive Ty where
  | atom (n : Nat)
  | arr (dom cod : Ty)
  | meet (left right : Ty)
  deriving DecidableEq, Repr

abbrev Theory := List (Ty × Ty)
abbrev Ctx := Nat → Ty
def push (a : Ty) (g : Ctx) : Ctx
  | 0 => a
  | i+1 => g i

inductive Equal (E : Theory) : Ty → Ty → Prop where
  | given : (a,b) ∈ E → Equal E a b
  | refl (a) : Equal E a a
  | symm : Equal E a b → Equal E b a
  | trans : Equal E a b → Equal E b c → Equal E a c
  | arr : Equal E a b → Equal E c d → Equal E (.arr a c) (.arr b d)
  | meet : Equal E a b → Equal E c d → Equal E (.meet a c) (.meet b d)

inductive Has (E : Theory) : Ctx → Term → Ty → Prop where
  | var (g i) : Has E g (.var i) (g i)
  | lam : Has E (push a g) m b → Has E g (.lam m) (.arr a b)
  | app : Has E g f (.arr a b) → Has E g u a → Has E g (.app f u) b
  | pair : Has E g m a → Has E g m b → Has E g m (.meet a b)
  | left : Has E g m (.meet a b) → Has E g m a
  | right : Has E g m (.meet a b) → Has E g m b
  | conv : Has E g m a → Equal E a b → Has E g m b

def Typed (E : Theory) (m : Term) := ∃ g a, Has E g m a

def Safe (E : Theory) : Prop := ∀ ⦃g m a⦄, Has E g m a → Strong m

/-- How many variable declarations does this term need? -/
def width : Term → Nat
  | .var i => i+1
  | .lam b => width b - 1
  | .app f u => max (width f) (width u)

theorem Has.restrict (t : Has E g m a) (h : Ctx) (agree : ∀ i, i < width m → h i = g i) :
    Has E h m a := by
  induction t generalizing h with
  | var g i => rw [← agree i (Nat.lt_succ_self _)]; exact .var h i
  | lam _ ih =>
    apply Has.lam
    apply ih
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact agree i (by simp only [width]; omega)
  | app _ _ ih iu =>
    simp only [width] at agree
    exact .app (ih h fun i l => agree i (by omega)) (iu h fun i l => agree i (by omega))
  | pair _ _ ih ik => exact .pair (ih h agree) (ik h agree)
  | left _ ih => exact .left (ih h agree)
  | right _ ih => exact .right (ih h agree)
  | conv _ e ih => exact .conv (ih h agree) e

def lookup (xs : List Ty) : Ctx := fun i => xs[i]?.getD (.atom 0)

/-- Default values outside the finite context are never read. -/
def FiniteSafe (E : Theory) : Prop :=
  ∀ (xs : List Ty) (m a), width m ≤ xs.length → Has E (lookup xs) m a → Strong m

theorem finite_iff (E : Theory) : FiniteSafe E ↔ Safe E := by
  constructor
  · intro h g m a t
    let xs := List.ofFn (fun i : Fin (width m) => g i)
    apply h xs m a (by simp [xs])
    refine t.restrict _ ?_
    intro i hi
    have bound : i < xs.length := by simpa [xs] using hi
    rw [lookup, List.getElem?_eq_getElem bound]
    simp [xs]
  · exact fun h _ _ _ _ t => h t

theorem Has.ren (t : Has E g m a) {h : Ctx} (r : Nat → Nat) (e : ∀ i, h (r i) = g i) :
    Has E h (rename r m) a := by
  induction t generalizing h r with
  | var _ i => rw [← e i]; exact .var _ _
  | lam _ ih =>
    apply Has.lam
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact e i
  | app _ _ ih iu => exact .app (ih r e) (iu r e)
  | pair _ _ ih ik => exact .pair (ih r e) (ik r e)
  | left _ ih => exact .left (ih r e)
  | right _ ih => exact .right (ih r e)
  | conv _ eq ih => exact .conv (ih r e) eq

theorem Has.weaken (t : Has E g m a) (b : Ty) :
    Has E (push b g) (rename Nat.succ m) a := t.ren _ (fun _ => rfl)

def tailCtx (g : Ctx) : Ctx := fun i => g (i+1)
theorem push_tail (g : Ctx) : push (g 0) (tailCtx g) = g := by
  funext i; cases i <;> rfl

end FrontierResearch
