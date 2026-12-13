import FrontierResearch.Numerical.Rules

namespace FrontierResearch.Numerical
open Counter Counter.Coding

theorem select {c : α → Nat} {xs : List α} (h : x ∈ xs) :
    ∃ j, grab (seq c xs) j = c x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨0,first_link _ _⟩
    · obtain ⟨i,q⟩ := ih h
      exact ⟨i+1,(grab_link _ _ _).trans q⟩

theorem print_type (e) (t : Ty) : Proved operation e (okType (ty t)) := by
  induction t with
  | atom i => exact fire 0 0 0 0 i 0 rfl .base .base
  | arr a b p q => exact fire 1 0 0 0 (ty a) (ty b) rfl p q
  | meet a b p q => exact fire 2 0 0 0 (ty a) (ty b) rfl p q

theorem print_list (E : Theory) : Proved operation 0 (okList (theory E)) := by
  induction E with
  | nil => exact fire 4 0 0 0 0 0 rfl .base .base
  | cons p E ih =>
    obtain ⟨a,b⟩ := p
    have pair : Proved operation 0 (okPair (ty a) (ty b)) :=
      fire 3 0 0 0 (ty a) (ty b) rfl (print_type _ _) (print_type _ _)
    exact fire 5 (theory E) 0 0 (ty a) (ty b) rfl pair ih

theorem print_equal (h : Equal E a b) : Proved operation (theory E) (eqn (ty a) (ty b)) := by
  induction h with
  | @given a b h =>
    obtain ⟨j,p⟩ := select (c := fun x : Ty × Ty => link (ty x.1) (ty x.2)) h
    change grab (theory E) j = link (ty a) (ty b) at p
    apply fire 6 j 0 0 0 0 _ .base .base
    simp [rule,p]
  | refl a => exact fire 7 0 0 0 (ty a) 0 rfl .base .base
  | @symm a b _ p => exact fire 8 0 0 0 (ty a) (ty b) rfl p .base
  | @trans a b c _ _ p q => exact fire 9 0 0 (ty b) (ty a) (ty c) rfl p q
  | @arr a b c d _ _ p q => exact fire 10 (ty a) (ty b) 0 (ty c) (ty d) rfl p q
  | @meet a b c d _ _ p q => exact fire 11 (ty a) (ty b) 0 (ty c) (ty d) rfl p q

def Agrees (x : Nat) (g : Ctx) (n : Nat) := ∀ j, j < n → grab x j = ty (g j)

theorem enough (g n) : ∃ x, Agrees x g n := by
  induction n generalizing g with
  | zero => exact ⟨0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨x,k⟩ := ih (tailCtx g)
    refine ⟨link (ty (g 0)) x,?_⟩
    intro j h
    cases j with
    | zero => exact first_link _ _
    | succ j => exact (grab_link _ _ _).trans (k j (Nat.lt_of_succ_lt_succ h))

theorem print_has (h : Has E g m a) (k : Agrees x g (width m)) :
    Proved operation (theory E) (typing x (tm m) (ty a)) := by
  induction h generalizing x with
  | var g i =>
    rw [← k _ (Nat.lt_succ_self _)]
    exact fire 12 x i 0 0 0 rfl .base .base
  | @lam a g m b _ p =>
    apply fire 13 x (tm m) 0 (ty a) (ty b) rfl _ .base
    apply p
    intro j e
    cases j with
    | zero => exact first_link _ _
    | succ j => exact (grab_link _ _ _).trans (k j (by rw [width]; omega))
  | @app g f a b u _ _ p q =>
    rw [width] at k
    exact fire 14 x (tm f) (tm u) (ty a) (ty b) rfl
      (p (fun i d => k i (by omega))) (q (fun i d => k i (by omega)))
  | @pair g m a b _ _ p q => exact fire 15 x (tm m) 0 (ty a) (ty b) rfl (p k) (q k)
  | @left g m a b _ p => exact fire 16 x (tm m) 0 (ty a) (ty b) rfl (p k) .base
  | @right g m a b _ p => exact fire 17 x (tm m) 0 (ty a) (ty b) rfl (p k) .base
  | @conv g m a b _ e p => exact fire 18 x (tm m) 0 (ty a) (ty b) rfl (p k) (print_equal e)

theorem print_subject (h : Typed E m) : Proved operation (theory E) (subject (tm m)) := by
  obtain ⟨g,a,k⟩ := h
  obtain ⟨x,w⟩ := enough g (width m)
  exact fire 19 x (tm m) 0 (ty a) 0 rfl (print_has k w) .base

end FrontierResearch.Numerical
