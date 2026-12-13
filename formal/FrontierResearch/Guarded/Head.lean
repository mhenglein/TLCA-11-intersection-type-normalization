import FrontierResearch.Marker.Real

/-! Weak head cost ignores all work below lambdas and inside arguments.
An arbitrary reduction may shorten the remaining head path, never lengthen it. -/
namespace FrontierResearch.Guarded
open Marker

inductive Spine : Term → Prop where
  | var (i) : Spine (.var i)
  | app : Spine f → Spine (.app f u)

inductive Budget : Nat → Term → Prop where
  | lam : Budget k (.lam b)
  | var : Spine m → Budget k m
  | back : Head m n → Budget k n → Budget (k+1) m

def Weak (m : Term) := ∃ k, Budget k m

theorem Weak.back (e : Head m n) (h : Weak n) : Weak m := by
  obtain ⟨k,h⟩ := h
  exact ⟨k+1,.back e h⟩

private theorem part (h : Budget k m) : ∀ {f u}, m = .app f u → Weak f := by
  induction h with
  | lam => intros; contradiction
  | var e =>
    rintro f u rfl
    cases e with | app v => exact ⟨0,.var v⟩
  | back s _ ih =>
    rintro f u rfl
    cases s with
    | beta => exact ⟨0,.lam⟩
    | left e => exact Weak.back e (ih rfl)

theorem Weak.left (h : Weak (.app f u)) : Weak f := by
  obtain ⟨_,k⟩ := h
  exact part k rfl

theorem Spine.step (h : Spine m) (s : Step m n) : Spine n := by
  induction h generalizing n with
  | var => cases s
  | app t ih =>
    cases s with
    | beta => cases t
    | left k => exact .app (ih k)
    | right => exact .app t

private theorem lift_sub (b : Term) {s t : Nat → Term} (e : ∀ i, Steps (s i) (t i)) :
    Steps (subst s b) (subst t b) := by
  induction b generalizing s t with
  | var => exact e _
  | app _ _ hf hu => exact (hf e).under_app (hu e)
  | lam _ ih =>
    apply (ih (s := lift s) (t := lift t) _).under_lam
    intro i
    cases i with
    | zero => exact .refl _
    | succ i =>
      change Steps (rename Nat.succ (s i)) (rename Nat.succ (t i))
      -- Renaming every step does not change the length of a path.
      have shift {x y : Term} (h : Steps x y) :
          Steps (rename Nat.succ x) (rename Nat.succ y) := by
        induction h with
        | refl => exact .refl _
        | cons st _ ih => exact .cons (rename_step st _) ih
      exact shift (e i)

/-- A step different from the current weak head step leaves a residual
of that head step. Duplicated arguments may require several steps. -/
theorem residual (d : Head m v) (s : Step m n) :
    n = v ∨ ∃ z, Head n z ∧ Steps v z := by
  induction d generalizing n with
  | beta b u =>
    cases s with
    | beta => exact .inl rfl
    | left h =>
      cases h with
      | lam k => exact .inr ⟨_,.beta _ _,.cons (subst_step k (one u)) (.refl _)⟩
    | right h =>
      refine .inr ⟨_,.beta _ _,lift_sub b ?_⟩
      intro i
      cases i with
      | zero => exact .cons h (.refl _)
      | succ => exact .refl _
  | left d ih =>
    cases s with
    | beta => cases d
    | right h => exact .inr ⟨_,.left d,(Steps.refl _).under_app (.cons h (.refl _))⟩
    | left h =>
      rcases ih h with rfl | ⟨z,k,p⟩
      · exact .inl rfl
      · exact .inr ⟨_,.left k,p.under_app (.refl _)⟩

theorem Budget.more (h : Budget k m) : Budget (k+1) m := by
  induction h with
  | lam => exact .lam
  | var e => exact .var e
  | back s _ ih => exact .back s ih

theorem Budget.path (h : Budget k m) (p : Steps m n) : Budget k n := by
  induction k generalizing m n with
  | zero =>
    induction p with
    | refl => exact h
    | cons s _ ih =>
      apply ih
      cases h with
      | lam => cases s; exact .lam
      | var e => exact .var (e.step s)
  | succ k smaller =>
    induction p with
    | refl => exact h
    | cons s _ ih =>
      apply ih
      cases h with
      | lam => cases s; exact .lam
      | var e => exact .var (e.step s)
      | back d b =>
        rcases residual d s with rfl | ⟨_,k,p⟩
        · exact b.more
        · exact .back k (smaller b p)

theorem no_root_return (h : Weak (.app (.lam b) u)) (p : Steps (inst b u) (.app (.lam b) u)) :
    False := by
  obtain ⟨k,h⟩ := h
  induction k with
  | zero =>
    cases h with
    | var v => cases v with | app w => cases w
  | succ k ih =>
    cases h with
    | var v => cases v with | app w => cases w
    | back d t =>
      cases d with
      | beta => exact ih (t.path p)
      | left e => cases e

end FrontierResearch.Guarded
