import FrontierResearch.Basis

/-! Every failure can be exposed by one application of a closed normal form
to the identity. Only a fixed result type and intersections of endomorphism
types on arrows are needed on the side with equations. -/
namespace FrontierResearch

def ident : Term := .lam (.var 0)
def Normal (m : Term) : Prop := ∀ n, ¬ Step m n

def target := Ty.arr (.atom 0) (.atom 0)
def defaultCtx : Ctx := fun _ => .atom 0

inductive Bundle : Ty → Prop where
  | unit (a b) : Bundle (.arr (.arr a b) (.arr a b))
  | both : Bundle a → Bundle b → Bundle (.meet a b)

/-- A single output shape suffices. The identity requires no conversion. -/
def Marked (X : Family) (E : Theory) : Prop :=
  ∃ d, Bundle d ∧ X E defaultCtx (.arr d target)

def RestrictedTest (E : Theory) : Prop :=
  ∀ X, Basis 0 .full X → Marked X E → AcceptsUnit X []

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

/-- Discharge all free declarations. The surrounding lambdas reflect
strong normalization since reduction may enter any binder. -/
theorem close_term (t : Typed E m) (k : Nat) :
    ∃ n, width n = width m - k ∧ Typed E n ∧ (Strong n → Strong m) := by
  induction k with
  | zero => exact ⟨m,rfl,t,id⟩
  | succ k ih =>
    obtain ⟨n,w,⟨g,a,h⟩,r⟩ := ih
    have b : Has E (push (g 0) (tailCtx g)) n a := by rw [push_tail]; exact h
    exact ⟨.lam n,by simp only [width]; omega,⟨_,_,.lam b⟩,fun s => r (child Term.lam (fun _ _ => Step.lam) s)⟩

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

/-- A closed normal probe for an arbitrary derivation, including when m
is open. The wrapper (λ_.I) n fixes the result and preserves divergence
inside its argument. -/
theorem make_probe (t : Typed E m) :
    ∃ f, width f = 0 ∧ Normal f ∧ Marked (profile f) E ∧
      ThreeToId (.app f ident) ∧ (Strong (.app f ident) → Strong m) := by
  obtain ⟨n,w,⟨g,a,tn⟩,r⟩ := close_term t (width m)
  have closed : width n = 0 := by omega
  let u := Term.app (.lam ident) n
  have wu : width u = 0 := by simp [u,ident,width,closed]
  have tu : Has E defaultCtx u target :=
    .app (.lam (.lam (.var _ _))) (tn.restrict _ (by intro i hi; omega))
  obtain ⟨d,hd,body⟩ := guarded tu
  let f := Term.lam (guard 0 Nat.succ u)
  refine ⟨f,?_,?_,⟨d,hd,.lam (body _ 0 Nat.succ (fun _ => .var _ _) (.var _ _))⟩,erase_in_three n,?_⟩
  · have h := guard_width u 0 Nat.succ (k := 1) (by decide) (by intro i hi; omega)
    simp only [f,width]; omega
  · intro _ step
    unfold f at step
    cases step with
    | lam s => exact guard_normal u 0 Nat.succ _ s
  · intro sn
    have h := strong_of_steps (single_reduces u) sn
    exact r (child (Term.app (.lam ident)) (fun _ _ => Step.right) h)

def Probe (E : Theory) : Prop :=
  ∀ ⦃f⦄, width f = 0 → Normal f → Typed E (.app f ident) → Strong (.app f ident)

theorem Safe.identity (safe : Safe E) : IdentityTest E := by
  intro X gen accepts
  obtain ⟨m,rfl,w,_,_⟩ := gen.realize
  have closed : width m = 0 := by omega
  obtain ⟨_,_,t⟩ := (accepts_iff closed E).mp accepts
  exact (accepts_iff closed []).mpr (ordinary_complete (safe t))

theorem IdentityTest.probe (test : IdentityTest E) : Probe E := by
  intro f w nf t
  have gen := (basis_of_normal f (Nat.le_of_eq w) nf).1
  have yes := test _ gen ((accepts_iff w E).mpr t)
  exact (ordinary_iff _).mp ((accepts_iff w []).mp yes)

theorem Probe.restricted (test : Probe E) : RestrictedTest E := by
  intro X gen marked
  obtain ⟨f,rfl,w,nf,_⟩ := gen.realize
  have closed : width f = 0 := by omega
  obtain ⟨d,hd,h⟩ := marked
  have t : Typed E (.app f ident) := ⟨_,_,.app h (hd.identity _ _)⟩
  exact (accepts_iff closed []).mpr (ordinary_complete (test closed nf t))

theorem RestrictedTest.safe (test : RestrictedTest E) : Safe E := by
  intro g m a t
  obtain ⟨f,w,nf,marked,_,reflect⟩ := make_probe (m := m) (E := E) ⟨g,a,t⟩
  have yes := test _ (basis_of_normal f (Nat.le_of_eq w) nf).1 marked
  exact reflect ((ordinary_iff _).mp ((accepts_iff w []).mp yes))

/-- The restricted test still detects failures even when a three-step
normalization path to I must exist and the result type is prescribed. -/
theorem three_iff (E : Theory) : Safe E ↔
    ∀ f, width f = 0 → Normal f → Has E defaultCtx (.app f ident) target →
      ThreeToId (.app f ident) → Strong (.app f ident) := by
  constructor
  · exact fun s _ _ _ t _ => s t
  · intro h g m a t
    obtain ⟨f,w,nf,⟨d,hd,tf⟩,short,reflect⟩ := make_probe (m := m) (E := E) ⟨g,a,t⟩
    exact reflect (h f w nf (.app tf (hd.identity _ _)) short)

theorem probe_iff (E) : Safe E ↔ Probe E :=
  ⟨fun s => s.identity.probe, fun t => t.restricted.safe⟩

theorem identity_iff (E) : Safe E ↔ IdentityTest E :=
  ⟨Safe.identity,fun t => t.probe.restricted.safe⟩

theorem restricted_iff (E) : Safe E ↔ RestrictedTest E :=
  ⟨fun s => s.identity.probe.restricted,RestrictedTest.safe⟩

theorem tlca11 (E) : FiniteSafe E ↔ RestrictedTest E :=
  (finite_iff E).trans (restricted_iff E)

end FrontierResearch
