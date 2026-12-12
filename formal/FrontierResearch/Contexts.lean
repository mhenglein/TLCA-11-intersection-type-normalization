import FrontierResearch.Rules

/-! Transport of derivations. No decomposition of equal arrows is used. -/
namespace FrontierResearch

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

/-- Read a derivation backwards along a renaming. The new declarations
need only support the old ones. This includes projection out of a meet. -/
theorem Has.pull (t : Has E g n a) (r : Nat → Nat) (eq : n = rename r m)
    {h : Ctx} (e : ∀ i, Has E h (.var i) (g (r i))) : Has E h m a := by
  induction t generalizing h r m with
  | var g i =>
    cases m <;> simp only [rename, Term.var.injEq, reduceCtorEq] at eq
    subst i; exact e _
  | lam _ ih =>
    cases m <;> simp only [rename, Term.lam.injEq, reduceCtorEq] at eq
    apply Has.lam
    apply ih _ eq
    intro i
    cases i with
    | zero => exact .var _ _
    | succ i => exact (e i).weaken _
  | app _ _ ih iu =>
    cases m <;> simp only [rename, Term.app.injEq, reduceCtorEq] at eq
    exact .app (ih r eq.1 e) (iu r eq.2 e)
  | pair _ _ ih ik => exact .pair (ih r eq e) (ik r eq e)
  | left _ ih => exact .left (ih r eq e)
  | right _ ih => exact .right (ih r eq e)
  | conv _ c ih => exact .conv (ih r eq e) c

def Refines (E : Theory) (h g : Ctx) := ∀ i, Has E h (.var i) (g i)

theorem Has.change (t : Has E g m a) (e : Refines E h g) : Has E h m a :=
  t.pull id (rename_id _).symm e

def merge (g h : Ctx) : Ctx := fun i => .meet (g i) (h i)
theorem merge_l (E g h) : Refines E (merge g h) g :=
  fun i => .left (.var (merge g h) i)
theorem merge_r (E g h) : Refines E (merge g h) h :=
  fun i => .right (.var (merge g h) i)

def tailCtx (g : Ctx) : Ctx := fun i => g (i+1)
theorem push_tail (g : Ctx) : push (g 0) (tailCtx g) = g := by
  funext i; cases i <;> rfl

/-- Every substituted variable has a default type, even when unused. -/
def Realizes (E : Theory) (g : Ctx) (s : Nat → Term) (k : Ctx) :=
  ∀ i, Has E g (s i) (k i)

theorem Realizes.lifted (e : Realizes E g s k) (a) :
    Realizes E (push a g) (lift s) (push a k) := by
  intro i
  cases i with
  | zero => exact .var _ _
  | succ i => exact (e i).weaken _

private theorem variable_case {g : Ctx} {s : Nat → Term}
    (t : Has E g (s i) a) (e : Realizes E g s k) :
    ∃ h, Has E h (.var i) a ∧ Realizes E g s h := by
  let h : Ctx := fun j => if j = i then a else k j
  refine ⟨h, ?_, ?_⟩
  · simpa [h] using Has.var (E := E) h i
  · intro j
    by_cases hj : j = i
    · subst j; simpa [h] using t
    · simpa [h,hj] using e j

/-- Inverse simultaneous substitution. Multiple requests for the same
variable are combined by intersection, including under abstractions. -/
theorem Has.inverse (t : Has E g n a) {s : Nat → Term} (eq : n = subst s m)
    (e : Realizes E g s k) : ∃ h, Has E h m a ∧ Realizes E g s h := by
  induction t generalizing s m k with
  | var g i =>
    cases m with
    | var j => exact variable_case (i := j) (eq ▸ Has.var g i : Has E g (subst s (.var j)) _) e
    | lam | app => contradiction
  | @lam a g b c t ih =>
    cases m with
    | var j =>
      have z : Has E g (s j) (.arr a c) := by rw [show s j = _ from eq.symm]; exact .lam t
      exact variable_case z e
    | app => contradiction
    | lam body =>
      obtain ⟨h,th,real⟩ := ih (m := body) (Term.lam.inj eq) (e.lifted a)
      refine ⟨tailCtx h, .lam (th.change ?_), ?_⟩
      · intro i
        cases i with
        | zero =>
          have z : Has E (push a g) (.var 0) (h 0) := real 0
          apply z.restrict
          intro i hi
          have : i = 0 := by simp [width] at hi; omega
          subst i; rfl
        | succ i => exact .var _ _
      · intro i
        exact (real (i+1)).pull Nat.succ rfl (fun _ => .var _ _)
  | @app g f a b u tf tu ih iu =>
    cases m with
    | var j =>
      have z : Has E g (s j) b := by rw [show s j = _ from eq.symm]; exact .app tf tu
      exact variable_case z e
    | lam => contradiction
    | app x y =>
      obtain ⟨h,hx,rx⟩ := ih (m := x) (Term.app.inj eq).1 e
      obtain ⟨j,hy,ry⟩ := iu (m := y) (Term.app.inj eq).2 e
      exact ⟨merge h j, .app (hx.change (merge_l _ _ _)) (hy.change (merge_r _ _ _)),
        fun i => .pair (rx i) (ry i)⟩
  | pair _ _ ih ik =>
    obtain ⟨h,th,rh⟩ := ih eq e
    obtain ⟨j,tj,rj⟩ := ik eq e
    exact ⟨merge h j, .pair (th.change (merge_l _ _ _)) (tj.change (merge_r _ _ _)),
      fun i => .pair (rh i) (rj i)⟩
  | left _ ih =>
    obtain ⟨h,th,rh⟩ := ih eq e
    exact ⟨h,.left th,rh⟩
  | right _ ih =>
    obtain ⟨h,th,rh⟩ := ih eq e
    exact ⟨h,.right th,rh⟩
  | conv _ c ih =>
    obtain ⟨h,th,rh⟩ := ih eq e
    exact ⟨h,.conv th c,rh⟩

theorem expand_head (t : Has E g (inst b u) c) (tu : Has E g u a) :
    Has E g (.app (.lam b) u) c := by
  have e : Realizes E g (one u) (push a g) := by
    intro i
    cases i with
    | zero => exact tu
    | succ i => exact .var _ _
  obtain ⟨h,th,r⟩ := t.inverse (m := b) rfl e
  refine .app (.lam (a := h 0) (th.change ?_)) (r 0)
  intro i
  cases i with
  | zero => exact .var _ _
  | succ i => exact (r (i+1)).weaken _

end FrontierResearch
