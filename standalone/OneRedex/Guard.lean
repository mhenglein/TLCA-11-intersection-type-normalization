import OneRedex.Rules

/-! A syntax-directed transformation from any term to a closed normal function.
Equations affect the typing proof only. No subject-reduction assumption is used. -/
namespace FrontierResearch

def target := Ty.arr (.atom 0) (.atom 0)
def defaultCtx : Ctx := fun _ => .atom 0

inductive Bundle : Ty → Prop where
  | unit (a b) : Bundle (.arr (.arr a b) (.arr a b))
  | both : Bundle a → Bundle b → Bundle (.meet a b)

theorem Bundle.identity (t : Bundle a) (E g) : Has E g ident a := by
  induction t with
  | unit => exact .lam (.var _ _)
  | both _ _ ih ik => exact .pair ih ik

/-- Move every application under the same fresh variable. -/
def guard (r : Nat) (ren : Nat → Nat) : Term → Term
  | .var i => .var (ren i)
  | .lam b => .lam (guard (r + 1) (upRen ren) b)
  | .app f u => .app (.app (.var r) (guard r ren f)) (guard r ren u)

def single (m : Term) : Term := .app (.lam (guard 0 Nat.succ m)) ident

theorem guard_normal (m : Term) (r : Nat) (ren : Nat → Nat) :
    Normal (guard r ren m) := by
  induction m generalizing r ren with
  | var => intro n h; cases h
  | lam b ih =>
      intro n h
      cases h with
      | lam inner => exact ih (r := r + 1) (ren := upRen ren) _ inner
  | app f u ihf ihu =>
      intro n h
      change Step
        (.app (.app (.var r) (guard r ren f)) (guard r ren u)) n at h
      cases h with
      | left inner =>
          cases inner with
          | left inner => cases inner
          | right inner => exact ihf r ren _ inner
      | right inner => exact ihu r ren _ inner

private theorem remove_guards (m : Term) (r : Nat) (ren out : Nat → Nat)
    (s : Nat → Term) (hr : s r = ident)
    (hv : ∀ i, s (ren i) = .var (out i)) :
    Steps (subst s (guard r ren m)) (rename out m) := by
  induction m generalizing r ren out s with
  | var i =>
      simpa [guard, subst, rename, hv] using Steps.refl (Term.var (out i))
  | lam b ih =>
      apply Steps.under_lam
      apply ih (r := r + 1) (ren := upRen ren) (out := upRen out)
        (s := lift s)
      · simp [lift, hr, ident, rename, upRen]
      · intro i
        cases i with
        | zero => rfl
        | succ i => simp [upRen, lift, hv, rename]
  | app f u ihf ihu =>
      simp only [guard, subst, hr, rename]
      exact .cons (.left (.beta (.var 0) _))
        ((ihf r ren out s hr hv).under_app (ihu r ren out s hr hv))

theorem single_reduces (m : Term) : Steps (single m) m := by
  apply Steps.cons (.beta _ _)
  simpa [single, inst, rename_id] using
    remove_guards m 0 Nat.succ id (one ident) rfl (fun _ => rfl)

theorem guard_width (m : Term) (r : Nat) (ren : Nat → Nat)
    (hr : r < k) (hn : ∀ i, i < width m → ren i < k) :
    width (guard r ren m) ≤ k := by
  induction m generalizing r ren k with
  | var i => exact hn i (Nat.lt_succ_self _)
  | lam b ih =>
    have h := ih (r + 1) (upRen ren) (k := k+1) (by omega) (by
      intro i hi
      cases i with
      | zero => simp [upRen]
      | succ i =>
        simp only [width] at hn
        exact Nat.succ_lt_succ (hn i (by omega)))
    simp only [guard,width]; omega
  | app f u ih iu =>
    simp only [width] at hn
    have hf := ih r ren hr (fun i l => hn i (by omega))
    have hu := iu r ren hr (fun i l => hn i (by omega))
    simp only [guard,width]; omega

theorem guarded (t : Has E g m a) :
    ∃ d, Bundle d ∧ ∀ (h : Ctx) (r : Nat) (ren : Nat → Nat),
      (∀ i, Has E h (.var (ren i)) (g i)) → Has E h (.var r) d →
      Has E h (guard r ren m) a := by
  induction t with
  | var _ i => exact ⟨_, .unit (.atom 0) (.atom 0),fun _ _ _ e _ => e i⟩
  | @lam a _ _ _ _ ih =>
    obtain ⟨d,hd,body⟩ := ih
    refine ⟨d,hd,fun h r ren e z => .lam (body _ _ _ ?_ (z.weaken a))⟩
    intro i
    cases i with
    | zero => exact .var _ _
    | succ i => exact (e i).weaken a
  | @app _ _ a b _ _ _ ih iu =>
    obtain ⟨d,hd,f⟩ := ih
    obtain ⟨j,hj,u⟩ := iu
    exact ⟨_, .both (.unit a b) (.both hd hj),fun h r ren e z =>
      .app (.app (.left z) (f h r ren e (.left (.right z)))) (u h r ren e (.right (.right z)))⟩
  | pair _ _ ih ik =>
    obtain ⟨d,hd,l⟩ := ih
    obtain ⟨j,hj,r⟩ := ik
    exact ⟨_,.both hd hj,fun h i ren e z => .pair (l h i ren e (.left z)) (r h i ren e (.right z))⟩
  | left _ ih =>
    obtain ⟨d,hd,k⟩ := ih
    exact ⟨d,hd,fun h i ren e z => .left (k h i ren e z)⟩
  | right _ ih =>
    obtain ⟨d,hd,k⟩ := ih
    exact ⟨d,hd,fun h i ren e z => .right (k h i ren e z)⟩
  | conv _ eq ih =>
    obtain ⟨d,hd,k⟩ := ih
    exact ⟨d,hd,fun h i ren e z => .conv (k h i ren e z) eq⟩

theorem strong_of_steps (h : Steps m n) : Strong m → Strong n := by
  intro hm
  induction h with
  | refl => exact hm
  | cons step _ ih => exact ih (hm.inv step)

private theorem child (C : Term → Term) (up : ∀ ⦃m n⦄, Step m n → Step (C m) (C n))
    (h : Strong (C x)) : Strong x := by
  suffices ∀ z, Strong z → ∀ y, z = C y → Strong y from this _ h x rfl
  intro z sn
  induction sn with
  | intro z _ ih =>
    rintro y rfl
    exact .intro _ (fun n s => ih _ (up s) n rfl)

/-- Close m by adding binders. Reduction is allowed under each binder. -/
def bindAll : Nat → Term → Term
  | 0, m => m
  | k+1, m => .lam (bindAll k m)

def closed (m : Term) := bindAll (width m) m

private theorem closed_width (m : Term) : width (closed m) = 0 := by
  have h : ∀ k, width (bindAll k m) = width m - k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [bindAll,width,ih]; omega
  exact (h _).trans (Nat.sub_self _)

theorem close_term (t : Typed E m) (k : Nat) :
    Typed E (bindAll k m) ∧ (Strong (bindAll k m) → Strong m) := by
  induction k with
  | zero => exact ⟨t,id⟩
  | succ k ih =>
    obtain ⟨⟨g,a,h⟩,r⟩ := ih
    have b : Has E (push (g 0) (tailCtx g)) (bindAll k m) a := by rw [push_tail]; exact h
    exact ⟨⟨_,_,.lam b⟩,fun s => r (child Term.lam (fun _ _ => Step.lam) s)⟩

/-- The short path erases the entire simulated computation in step three. -/
def ThreeToId (x : Term) : Prop :=
  ∃ y z, Step x y ∧ Step y z ∧ Step z ident

theorem erase_in_three (n : Term) :
    ThreeToId (single (.app (.lam ident) n)) := by
  let b := guard 0 Nat.succ n
  let v := inst b ident
  exact ⟨.app (.app ident (.lam ident)) v, .app (.lam ident) v,
    .beta (.app (.app (.var 0) (.lam ident)) b) ident,
    .left (.beta (.var 0) (.lam ident)), .beta ident v⟩

/-- Fix the result by wrapping the closed input in an erasing application. -/
def probeFn (m : Term) := Term.lam (guard 0 Nat.succ (.app (.lam ident) (closed m)))

def Admits (E : Theory) (f : Term) :=
  ∃ d, Bundle d ∧ Has E defaultCtx f (.arr d target)

theorem Admits.call (h : Admits E f) : Has E defaultCtx (.app f ident) target := by
  obtain ⟨_,hd,tf⟩ := h
  exact .app tf (hd.identity _ _)

/-- The same explicit function works for every derivation of m. -/
theorem make_probe (t : Typed E m) :
    width (probeFn m) = 0 ∧ Normal (probeFn m) ∧ Admits E (probeFn m) ∧
    ThreeToId (.app (probeFn m) ident) ∧ (Strong (.app (probeFn m) ident) → Strong m) := by
  obtain ⟨⟨g,a,tn⟩,r⟩ := close_term t (width m)
  change Has E g (closed m) a at tn
  have w := closed_width m
  let u := Term.app (.lam ident) (closed m)
  have wu : width u = 0 := by simp [u,ident,width,w]
  have tu : Has E defaultCtx u target :=
    .app (.lam (.lam (.var _ _))) (tn.restrict _ (by intro i hi; omega))
  obtain ⟨d,hd,body⟩ := guarded tu
  refine ⟨?_,?_,⟨d,hd,.lam (body _ 0 Nat.succ (fun _ => .var _ _) (.var _ _))⟩,
    erase_in_three (closed m),?_⟩
  · have h := guard_width u 0 Nat.succ (k := 1) (by decide) (by intro i hi; omega)
    change width (guard 0 Nat.succ u) - 1 = 0
    omega
  · intro _ step
    unfold probeFn at step
    cases step with
    | lam s => exact guard_normal u 0 Nat.succ _ s
  · intro sn
    have h := strong_of_steps (single_reduces u) sn
    exact r (child (Term.app (.lam ident)) (fun _ _ => Step.right) h)

/-- The restricted test still detects failures even when a three-step
normalization path to I must exist and the result type is prescribed. -/
theorem three_iff (E : Theory) : Safe E ↔
    ∀ f, width f = 0 → Normal f → Has E defaultCtx (.app f ident) target →
      ThreeToId (.app f ident) → Strong (.app f ident) := by
  constructor
  · exact fun s _ _ _ t _ => s t
  · intro h g m a t
    obtain ⟨w,nf,admits,short,reflect⟩ := make_probe (m := m) (E := E) ⟨g,a,t⟩
    exact reflect (h _ w nf admits.call short)

end FrontierResearch
