import FrontierResearch.OneEquation.Pack
import FrontierResearch.Candidates
import FrontierResearch.Numerical.Types

namespace FrontierResearch.OneEquation
open Numerical

/-- The same term supplies both components, even if the two types coincide. -/
def tuple (m u : Term) : Term :=
  .lam (.app (.app (.var 0) (rename Nat.succ m)) (rename Nat.succ u))

def takeL : Term := .lam (.lam (.var 1))
def takeR : Term := .lam (.lam (.var 0))

theorem tuple_has (p : Has E g m x) (q : Has E g u y) :
    Has E g (tuple m u) (row x y x y) := by
  have send (c : Ty) :
      Has E g (tuple m u) (.arr (.arr x (.arr y c)) c) := by
    have k : Has E (push (.arr x (.arr y c)) g) (.var 0) (.arr x (.arr y c)) :=
      .var _ _
    exact .lam (.app (.app k (p.weaken _)) (q.weaken _))
  exact .pair (send x) (send y)

private theorem open_tuple (m u f : Term) :
    Step (.app (tuple m u) f) (.app (.app f m) u) := by
  unfold tuple
  have drop (x : Term) : subst (one f) (rename Nat.succ x) = x := by
    rw [subst_rename]
    exact subst_var _
  simpa only [inst, subst, one, drop] using
    Step.beta (.app (.app (.var 0) (rename Nat.succ m)) (rename Nat.succ u)) f

theorem take_left (m u : Term) : Steps (.app (tuple m u) takeL) m := by
  refine .cons (open_tuple _ _ _) (.cons (.left (.beta _ _)) (.cons (.beta _ _) ?_))
  change Steps (subst (one u) (rename Nat.succ m)) m
  rw [subst_rename, show (fun i => one u (Nat.succ i)) = Term.var from rfl, subst_var]
  exact .refl _

theorem take_right (m u : Term) : Steps (.app (tuple m u) takeR) u :=
  .cons (open_tuple _ _ _) (.cons (.left (.beta _ _)) (.cons (.beta _ _) (.refl _)))

/-- Every type has a variable in this one context. Each actual term uses
only a finite prefix, as checked by finite_iff. -/
theorem filler (E : Theory) (a : Ty) : ∃ m, Has E decode m a :=
  ⟨.var (Counter.Coding.ty a), by
    simpa only [decode_ty] using Has.var (E := E) decode (Counter.Coding.ty a)⟩

/-- A forward use of p, allowing beta steps to recover the input term. -/
def Moves (E : Theory) (p : Ty × Ty) : Prop :=
  ∀ ⦃m⦄, Has E decode m p.1 → ∃ n, Has E decode n p.2 ∧ Steps n m

theorem Moves.left (h : Moves E (combine p q)) : Moves E p := by
  intro m hm
  obtain ⟨u,hu⟩ := filler E q.1
  obtain ⟨w,hw,steps⟩ := h (tuple_has hm hu)
  have f : Has E decode takeL (.arr p.1 (.arr q.1 p.1)) :=
    .lam (.lam (.var (push q.1 (push p.1 decode)) 1))
  exact ⟨_, .app (.left hw) f, (steps.under_app (.refl _)).trans (take_left _ _)⟩

theorem Moves.right (h : Moves E (combine p q)) : Moves E q := by
  intro u hu
  obtain ⟨m,hm⟩ := filler E p.1
  obtain ⟨w,hw,steps⟩ := h (tuple_has hm hu)
  have f : Has E decode takeR (.arr p.1 (.arr q.1 q.1)) :=
    .lam (.lam (.var (push q.1 (push p.1 decode)) 0))
  exact ⟨_, .app (.right hw) f, (steps.under_app (.refl _)).trans (take_right _ _)⟩

theorem Moves.member (h : Moves E (pack F)) (p : t ∈ F) : Moves E t := by
  induction F with
  | nil => cases p
  | cons a F ih =>
    change Moves E (combine a (pack F)) at h
    rcases List.mem_cons.mp p with rfl | q
    · exact h.left
    · exact ih h.right q

theorem select (p : t ∈ E) : Moves [pack E] t := by
  have root : Moves [pack E] (pack E) := by
    intro m hm
    exact ⟨m, .conv hm (.given List.mem_cons_self), .refl _⟩
  exact root.member p

end FrontierResearch.OneEquation
