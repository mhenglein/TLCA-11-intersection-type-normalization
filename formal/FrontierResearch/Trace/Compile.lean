import FrontierResearch.Trace.Tables

namespace FrontierResearch.Trace

theorem combine_iff (f : α → Ty) (xs : Bundle α) :
    Has E g m (combine f xs) ↔ ∀ x ∈ entries xs, Has E g m (f x) := by
  rcases xs with ⟨x,xs⟩
  induction xs with
  | nil => simp [combine, entries]
  | cons y ys ih =>
    change Has E g m (.meet (f y) (combine f (x,ys))) ↔ _
    constructor
    · intro h z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ih.mp (.right h) _ (by simp [entries])
      rcases List.mem_cons.mp hz with rfl | hz
      · exact .left h
      · exact ih.mp (.right h) _ (by simp [entries,hz])
    · intro h
      exact .pair (h y (by simp [entries])) (ih.mpr fun z hz => h z (by
        simp only [entries,List.mem_cons] at *
        exact hz.imp_right Or.inr))

def context (g : List Slot) (γ : Ctx) := g.foldr (fun x h => push (symbolic x) h) γ

theorem select (γ : Ctx) (h : g[i]? = some x) :
    Has E (context g γ) (.var i) (symbolic x) := by
  induction g generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      simp at h
      subst x
      exact .var _ _
    | succ i =>
      have v := (ih (i := i) h).weaken (symbolic y)
      exact v

theorem Checks.typed (c : Checks g t a) (γ : Ctx) :
    Has E (context g γ) (term t) (label a) := by
  induction c with
  | stop h k => exact (combine_iff label _).mp (select γ h) _ k
  | grow h k _ ih =>
    have fn := (combine_iff (fun p : Demand × Nat => .arr (demand p.1) (label p.2)) _).mp
      (select (E := E) γ h) _ k
    apply Has.app fn
    exact (combine_iff _ _).mpr fun p hp => .lam (ih p hp)
  | move h m k _ ih =>
    have fn := (combine_iff (fun p : Nat × Nat × Nat =>
      .arr (role p.1) (.arr (label p.2.1) (label p.2.2))) _).mp (select (E := E) γ h) _ k
    exact .app (.app fn (select γ m)) ih

def close (xs : List Slot) (m : Term) := xs.foldl (fun b _ => Term.lam b) m

theorem close_typed (xs : List Slot) (h : Has E (context xs γ) m a) :
    Has E γ (close xs m) (curry symbolic xs a) := by
  induction xs generalizing m a with
  | nil => exact h
  | cons x xs ih => exact ih (.lam (a := symbolic x) h)

def program (s : Instance) (c : Code) := close s.slots (.lam (term c))

theorem program_typed (h : ∀ p ∈ entries s.goal, Checks (.mark p.1 :: s.slots) c p.2) :
    Has E γ (program s c) (T s) :=
  close_typed _ ((combine_iff _ _).mpr fun p hp => .lam ((h p hp).typed γ))

end FrontierResearch.Trace
