import FrontierResearch.Controls

/-! Equal size, exact leaf order and balanced polarities do not suffice. -/
namespace FrontierResearch

def balanced : Theory :=
  let a := Ty.atom 0
  let b := Ty.atom 1
  [(.meet a (.arr a (.arr b b)), .arr (.meet a (.arr a b)) b)]

theorem balanced_typing (g : Ctx) :
    Has balanced g omegaTerm (.arr (.atom 1) (.atom 1)) := by
  let a := Ty.atom 0
  let b := Ty.atom 1
  let p := Ty.meet a (.arr a b)
  let q := Ty.meet a (.arr a (.arr b b))
  have x : Has balanced (push p g) (.var 0) p := .var _ _
  have t : Has balanced g d (.arr p b) := .lam (.app (.right x) (.left x))
  have v : Has balanced g d q := .conv t (.symm (.given (by simp [balanced,p,q,a,b])))
  exact .app (.right v) (.left v)

theorem balanced_unsafe : ¬ Safe balanced :=
  fun s => not_strong_omega (s (balanced_typing (fun _ => .atom 0)))

def leaves : Ty → List Nat
  | .atom i => [i]
  | .arr a b | .meet a b => leaves a ++ leaves b

theorem balanced_leaves (h : Equal balanced a b) : leaves a = leaves b := by
  induction h with
  | given p => simp only [balanced, List.mem_singleton, Prod.mk.injEq] at p; rcases p with ⟨rfl,rfl⟩; rfl
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | arr _ _ ih ik | meet _ _ ih ik => simp only [leaves,ih,ik]

/-- Weights for positive and negative atom occurrences, arrows and meets.
An arrow flips the sign of its input. -/
def weight (p n : Nat → Nat) (r s : Nat) : Ty → Nat
  | .atom i => p i
  | .arr a b => r + weight n p r s a + weight p n r s b
  | .meet a b => s + weight p n r s a + weight p n r s b

theorem balanced_weight (h : Equal balanced a b) (p n : Nat → Nat) (r s : Nat) :
    weight p n r s a = weight p n r s b := by
  induction h generalizing p n with
  | given e =>
    simp only [balanced, List.mem_singleton, Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl⟩
    simp only [weight]
    omega
  | refl => rfl
  | symm _ ih => exact (ih p n).symm
  | trans _ _ ih ik => exact (ih p n).trans (ik p n)
  | arr _ _ ih ik => simp only [weight,ih n p,ik p n]
  | meet _ _ ih ik => simp only [weight,ih p n,ik p n]

private def atomName : Ty → Option Nat
  | .atom i => some i
  | _ => none

private theorem sameAtom (h : Equal balanced a b) : atomName a = atomName b := by
  induction h with
  | given e =>
    simp only [balanced, List.mem_singleton, Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl⟩; rfl
  | refl | arr | meet => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem balanced_atom (h : Equal balanced (.atom i) b) : b = .atom i := by
  have k := sameAtom h
  cases b <;> simp_all [atomName]

end FrontierResearch
