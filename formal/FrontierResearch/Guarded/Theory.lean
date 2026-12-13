import FrontierResearch.Period.TraceCycle

/-! A theory with an asymmetry in the result of self-application.
Every entry is an ordinary equation in the original syntax. -/
namespace FrontierResearch.Guarded

def X := Ty.atom 0
def q := Ty.atom 1
def r := Ty.atom 2
def incl (a b : Ty) := (a, Ty.meet a b)
def rules : Theory := [incl (.arr X r) X, incl X (.arr X q), incl r q]

theorem useIncl (e : incl a b ∈ E) (h : Has E g m a) : Has E g m b :=
  .right (.conv h (.given e))

theorem self (e : incl X (.arr X q) ∈ E) (h : Has E g m X) :
    Has E g (.app m m) q := .app (useIncl e h) h

def guardCtx : Ctx := fun _ => .arr q r
def delta := Term.lam (.app (.var 1) (.app (.var 0) (.var 0)))
def start := Term.app delta delta

theorem delta_type : Has rules guardCtx delta X := by
  apply useIncl (a := .arr X r) (by simp [rules])
  have x : Has rules (push X guardCtx) (.var 0) X := .var _ _
  have h : Has rules (push X guardCtx) (.var 1) (.arr q r) := .var _ _
  exact .lam (.app h (self (by simp [rules]) x))

theorem start_type : Has rules guardCtx start q :=
  self (by simp [rules]) delta_type

theorem start_step : Step start (.app (.var 0) start) := .beta _ _

theorem start_diverges : ¬ Strong start := by
  have aux : ∀ {t}, Strong t → ∀ f : Term → Term,
      (∀ ⦃u v⦄, Step u v → Step (f u) (f v)) → t = f start → False := by
    intro t ht
    induction ht with
    | intro t _ ih =>
      rintro f hf rfl
      exact ih _ (hf start_step) (fun u => f (.app (.var 0) u))
        (fun _ _ h => hf (.right h)) rfl
  exact fun h => aux h id (fun _ _ k => k) rfl

theorem unsafe_rules : ¬ FiniteSafe rules :=
  fun h => start_diverges ((finite_iff rules).mp h start_type)

/-- Reversing the output distinction as well permits a literal one-step cycle. -/
theorem reverse_control : ReachesCycle (incl q r :: rules) := by
  let E := incl q r :: rules
  have x : Has E (push X guardCtx) (.var 0) X := .var _ _
  have read : incl X (.arr X q) ∈ E := by simp [E,rules]
  have h : Has E guardCtx d X := useIncl (a := .arr X r) (by simp [E,rules])
    (.lam (useIncl List.mem_cons_self (self read x)))
  exact ⟨guardCtx,omegaTerm,q,omegaTerm,omegaTerm,self read h,.refl _,loop,.refl _⟩

end FrontierResearch.Guarded
