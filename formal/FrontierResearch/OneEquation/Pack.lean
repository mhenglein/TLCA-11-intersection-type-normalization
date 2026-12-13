import OneRedex.Rules

namespace FrontierResearch.OneEquation

/-- The selector domains depend only on the two source types. -/
def row (x y a b : Ty) : Ty :=
  .meet (.arr (.arr x (.arr y x)) a) (.arr (.arr x (.arr y y)) b)

def combine (p q : Ty × Ty) : Ty × Ty :=
  (row p.1 q.1 p.1 q.1, row p.1 q.1 p.2 q.2)

def pack (E : Theory) : Ty × Ty :=
  E.foldr combine (.atom 0, .atom 0)

/-- Every conversion by the single equation was already available in E. -/
theorem follows (E : Theory) : Equal E (pack E).1 (pack E).2 := by
  suffices ∀ F : Theory, (∀ p ∈ F, p ∈ E) → Equal E (pack F).1 (pack F).2 from
    this E (fun _ h => h)
  intro F
  induction F with
  | nil => intro _; exact .refl _
  | cons p F ih =>
    intro sub
    have h : Equal E p.1 p.2 := .given (sub p List.mem_cons_self)
    have k := ih (fun _ t => sub _ (List.mem_cons_of_mem _ t))
    exact .meet (.arr (.refl _) h) (.arr (.refl _) k)

private theorem convert (h : Equal [pack E] a b) : Equal E a b := by
  induction h with
  | given p =>
    have h := follows E
    rw [← List.mem_singleton.mp p] at h
    exact h
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ l r => exact .trans l r
  | arr _ _ l r => exact .arr l r
  | meet _ _ l r => exact .meet l r

theorem unpack (h : Has [pack E] g m a) : Has E g m a := by
  induction h with
  | var => exact .var _ _
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r
  | pair _ _ l r => exact .pair l r
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | conv _ e ih => exact .conv ih (convert e)

theorem safe (h : FiniteSafe E) : FiniteSafe [pack E] :=
  fun g m a w t => h g m a w (unpack t)

end FrontierResearch.OneEquation
