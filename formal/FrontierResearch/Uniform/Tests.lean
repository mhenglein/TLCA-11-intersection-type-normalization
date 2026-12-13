import FrontierResearch.Guarded.Theory

/-! Two identity tests on independent atoms. Reuse the world maps and arrows,
but here **every** marked variable may denote any strongly normalizing term. -/
namespace FrontierResearch.Uniform
open Marker

def Allows (s : Nat → Term) (w : World) :=
  ∀ i, match w i with
    | .plain _ => Inert (s i)
    | .slot _ => Strong (s i)

def All (P : Term → Prop) : Pred := fun w m => ∀ s, Allows s w → P (subst s m)
abbrev Clean := All Strong
abbrev Quiet := All Inert

theorem Allows.pull (h : Allows s v) (e : Map w v r) : Allows (fun i => s (r i)) w :=
  fun i => by rw [← e i]; exact h (r i)

theorem Allows.add (h : Allows s w) (p : match x with
    | Name.plain _ => Inert u | .slot _ => Strong u) :
    Allows (snoc u s) (shift w x) := by
  intro i
  cases i with
  | zero => exact p
  | succ i => exact h i

theorem All.ren (h : All P w m) (e : Map w v r) : All P v (rename r m) :=
  fun s hs => by rw [subst_rename]; exact h _ (hs.pull e)

def Before (w : World) (m n : Term) :=
  Head m n ∧ ∀ s, Allows s w → Ordinary.Expands (subst s m) (subst s n)

theorem Before.root (b) (h : Clean w u) : Before w (.app (.lam b) u) (inst b u) := by
  refine ⟨.beta _ _,fun s hs => ?_⟩
  have e := Head.unique ((Head.beta b u).sub s) (.beta (subst (lift s) b) (subst s u))
  rw [e]
  exact Ordinary.root _ (ordinary_complete (h _ hs))

theorem Before.left (h : Before w f g) : Before w (.app f u) (.app g u) :=
  ⟨.left h.1,fun s hs => (h.2 s hs).liftApp (subst s u)⟩

theorem Before.ren (h : Before w m n) (e : Map w v r) : Before v (rename r m) (rename r n) :=
  ⟨h.1.ren _,fun s hs => by rw [subst_rename,subst_rename]; exact h.2 _ (hs.pull e)⟩

structure Stable (P : Pred) : Prop where
  clean : ∀ ⦃w m⦄, P w m → Clean w m
  quiet : ∀ ⦃w m⦄, Quiet w m → P w m
  ren : ∀ ⦃w v r m⦄, Map w v r → P w m → P v (rename r m)
  back : ∀ ⦃w m n⦄, Before w m n → P w n → P w m

theorem Stable.arr (a : Stable P) (b : Stable Q) : Stable (Arrow P Q) where
  clean := by
    intro w f h s hs
    have x : P (shift w (.plain 0)) (.var 0) := a.quiet (fun _ e => e 0)
    have k := b.clean (h (Map.shifted _ _) x) _
      (hs.add (x := .plain 0) (u := .var 0) (variable_inert _))
    rw [subst,realize_push] at k
    exact sn_fun k
  quiet _ _ h _ _ e _ p := b.quiet fun s hs =>
    (All.ren h e s hs).apply (a.clean p s hs)
  ren _ _ _ _ e h := Arrow.ren h e
  back _ _ _ step h _ _ e _ u := b.back (step.ren e).left (h e u)

inductive Test (a : Nat) : Pred where
  | quiet : Quiet w m → Test a w m
  | mark : w i = .slot (.mark a) → Test a w (.var i)
  | back : Before w m n → Test a w n → Test a w m

theorem clean_test (h : Test a w m) : Clean w m := by
  intro s hs
  induction h with
  | quiet p => exact (p s hs).strong
  | @mark w i e => have k := hs i; rw [e] at k; exact k
  | back b _ ih =>
    obtain ⟨g,t,u⟩ := ordinary_complete (ih hs)
    obtain ⟨k,exp⟩ := b.2 s hs
    exact empty_safe (exp (merge_l [] k g) (u.change (merge_r [] k g)))

theorem stable (a) : Stable (Test a) where
  clean _ _ h := clean_test h
  quiet _ _ h := .quiet h
  ren := by
    intro w v r m e h
    induction h generalizing v r with
    | quiet p => exact .quiet (All.ren p e)
    | mark j => exact .mark ((e _).trans j)
    | back k _ ih => exact .back (k.ren e) (ih e)
  back _ _ _ b h := .back b h

def fresh (w : World) (a : Nat) := shift w (.slot (.mark a))

theorem Allows.plug (hu : Clean w u) (hs : Allows s w) :
    Allows (fun i => subst s (one u i)) (fresh w a) := by
  intro i
  cases i with
  | zero => exact hu s hs
  | succ i => exact hs i

theorem plug_quiet (q : Quiet (fresh w a) m) (uok : Clean w u) : Quiet w (inst m u) := by
  intro s hs
  rw [inst,subst_subst]
  exact q _ (hs.plug uok)

theorem plug_before (h : Before (fresh w a) m n) (uok : Clean w u) :
    Before w (inst m u) (inst n u) :=
  ⟨h.1.sub _,fun s hs => by
    rw [inst,inst,subst_subst,subst_subst]
    exact h.2 _ (hs.plug uok)⟩

/-- Same term in two worlds differing only in the newly pushed colour. -/
theorem joint (ok : Stable P) (hu : P w u) (ne : a ≠ b)
    (left : Test a (fresh w a) t) (right : Test b (fresh w b) t) : P w (inst t u) := by
  have cu := ok.clean hu
  generalize e : fresh w a = v at left
  induction left with
  | @quiet z m q => subst z; exact ok.quiet (plug_quiet q cu)
  | @mark z i mark =>
    subst z
    cases right with
    | quiet q => exact ok.quiet (plug_quiet q cu)
    | mark mark' =>
      cases i with
      | zero => exact hu
      | succ i =>
        have l : w i = .slot (.mark a) := mark
        have r : w i = .slot (.mark b) := mark'
        exact (ne (by injection l.symm.trans r with h; injection h)).elim
    | back step _ => cases step.1
  | @back z m n step _ ih =>
    subst z
    cases right with
    | quiet q => exact ok.quiet (plug_quiet q cu)
    | mark _ => cases step.1
    | back bstep after =>
      have eq := step.1.unique bstep.1
      apply ok.back (plug_before step cu)
      subst_vars
      exact ih after rfl

theorem two (ok : Stable P) (ne : a ≠ b)
    (l : Arrow (Test a) (Test a) w f) (r : Arrow (Test b) (Test b) w f) :
    Arrow P P w f := by
  intro v ρ e u hu
  let m := rename ρ f
  have first : Test a (fresh v a) (.app (rename Nat.succ m) (.var 0)) :=
    (Arrow.ren l e) (Map.shifted _ _) (.mark rfl)
  have second : Test b (fresh v b) (.app (rename Nat.succ m) (.var 0)) :=
    (Arrow.ren r e) (Map.shifted _ _) (.mark rfl)
  have h := joint ok hu ne first second
  have id : subst (one u) (rename Nat.succ m) = m := by rw [subst_rename]; exact subst_var m
  rw [inst,subst,id] at h
  exact h

theorem stable_type (t : Ty) : Stable (Sem Test t) := by
  induction t with
  | atom i => exact stable i
  | arr _ _ l r => exact l.arr r
  | meet _ _ l r =>
    exact {
      clean _ _ h := l.clean h.1
      quiet _ _ h := ⟨l.quiet h,r.quiet h⟩
      ren _ _ _ _ e h := ⟨l.ren e h.1,r.ren e h.2⟩
      back _ _ _ b h := ⟨l.back b h.1,r.back b h.2⟩ }

/-- The original seven typing rules, using arbitrary SN images at marks. -/
theorem fundamental (ok : Valid E Test) (t : Has E g m a) (s : Nat → Term)
    (env : ∀ i, Sem Test (g i) w (s i)) : Sem Test a w (subst s m) := by
  induction t generalizing s w with
  | var _ i => exact env i
  | @lam a g m b _ ih =>
    intro z r hr u hu
    have inner := ih (w := z) (extend s r u) (by
      intro i
      cases i with
      | zero => exact hu
      | succ i => exact (stable_type _).ren hr (env i))
    apply (stable_type b).back (.root _ ((stable_type a).clean hu))
    have e : inst (rename (upRen r) (subst (lift s) m)) u = subst (extend s r u) m := by
      simp only [inst,subst_rename,subst_subst]
      congr 1
      funext i
      cases i with
      | zero => rfl
      | succ i => simp only [lift,subst_rename,upRen,one,extend]; exact subst_vars _ _
    rw [e]
    exact inner
  | app _ _ ih ik => exact Arrow.apply (ih s env) (ik s env)
  | pair _ _ ih ik => exact ⟨ih s env,ik s env⟩
  | left _ ih => exact (ih s env).1
  | right _ ih => exact (ih s env).2
  | conv _ e ih => rw [← ok.congr e]; exact ih s env

theorem valid_safe (ok : Valid E Test) : FiniteSafe E := by
  apply (finite_iff _).mpr
  intro g m a t
  have env : ∀ i, Sem Test (g i) Name.plain (.var i) :=
    fun i => (stable_type _).quiet (fun _ hs => hs i)
  have sn := (stable_type a).clean (fundamental ok t _ env) Term.var (fun i => variable_inert i)
  simpa only [subst_var] using sn

def both (a b : Nat) :=
  Ty.meet (.arr (.atom a) (.atom a)) (.arr (.atom b) (.atom b))

def rule (a b : Nat) (t : Ty) := Guarded.incl (both a b) (.arr t t)

def Supported (E : Theory) :=
  ∀ e ∈ E, ∃ a b t, a ≠ b ∧ e = rule a b t

/-- Different entries may use different pairs. The requested type can
mention either test atom or contain arbitrary arrows and intersections. -/
theorem safe (supported : Supported E) : FiniteSafe E := by
  apply valid_safe
  intro x y h
  obtain ⟨a,b,t,ne,eq⟩ := supported _ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rw [Sem]
  funext w m
  exact propext ⟨fun k => ⟨k,two (stable_type t) ne k.1 k.2⟩,And.left⟩

end FrontierResearch.Uniform
