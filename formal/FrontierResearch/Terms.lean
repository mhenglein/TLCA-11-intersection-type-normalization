/- Adapted from TLCA 12, MIT. See sources/README.md for pinned files. -/
namespace FrontierResearch

/-- Curry-style subjects. Index 0 refers to the nearest term binder. -/
inductive Term where
  | var (index : Nat)
  | lam (body : Term)
  | app (fn arg : Term)
  deriving DecidableEq, Repr

/-- Extend a de Bruijn renaming under one binder. -/
def upRen (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => r n + 1

def rename (r : Nat → Nat) : Term → Term
  | .var i => .var (r i)
  | .lam m => .lam (rename (upRen r) m)
  | .app f u => .app (rename r f) (rename r u)

def lift (s : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i+1 => rename Nat.succ (s i)

def subst (s : Nat → Term) : Term → Term
  | .var i => s i
  | .lam m => .lam (subst (lift s) m)
  | .app f u => .app (subst s f) (subst s u)

def one (u : Term) : Nat → Term
  | 0 => u
  | i+1 => .var i

def inst (body arg : Term) : Term := subst (one arg) body

/-- One beta contraction, allowed at any position. -/
inductive Step : Term → Term → Prop where
  | beta (body arg : Term) : Step (.app (.lam body) arg) (inst body arg)
  | lam : Step m n → Step (.lam m) (.lam n)
  | left : Step f g → Step (.app f u) (.app g u)
  | right : Step u v → Step (.app f u) (.app f v)

inductive Steps : Term → Term → Prop where
  | refl (m : Term) : Steps m m
  | cons : Step m n → Steps n u → Steps m u

theorem Steps.trans (l : Steps m n) (r : Steps n u) : Steps m u := by
  induction l with
  | refl => exact r
  | cons step _ ih => exact .cons step (ih r)

theorem Steps.under_lam (h : Steps m n) : Steps (.lam m) (.lam n) := by
  induction h with
  | refl => exact .refl _
  | cons step _ ih => exact .cons (.lam step) ih

theorem Steps.under_app (hf : Steps f g) (hu : Steps u v) : Steps (.app f u) (.app g v) := by
  have right : Steps (.app g u) (.app g v) := by
    induction hu with
    | refl => exact .refl _
    | cons step _ ih => exact .cons (.right step) ih
  induction hf with
  | refl => exact right
  | cons step _ ih => exact .cons (.left step) (ih right)

theorem rename_id (m : Term) : rename id m = m := by
  have shift : upRen id = id := by funext i; cases i <;> rfl
  induction m with
  | var => rfl
  | lam m ih => simp [rename, shift, ih]
  | app f u hf hu => simp [rename, hf, hu]


theorem subst_vars (m : Term) (r : Nat → Nat) :
    subst (fun i => .var (r i)) m = rename r m := by
  induction m generalizing r with
  | var => rfl
  | app f t hf ht => simp [subst, rename, hf, ht]
  | lam b ih =>
    simp only [subst, rename, Term.lam.injEq]
    rw [← ih]
    congr 1
    funext i
    cases i <;> rfl

@[simp] theorem subst_var (m : Term) : subst Term.var m = m :=
  (subst_vars m id).trans (rename_id _)

/-- Strong normalization for beta reduction, including under binders. -/
abbrev Strong (m : Term) := Acc (fun n m => Step m n) m

end FrontierResearch
