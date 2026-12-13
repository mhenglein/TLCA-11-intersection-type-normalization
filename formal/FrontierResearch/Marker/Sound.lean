import FrontierResearch.Marker.World

namespace FrontierResearch.Marker

inductive Plain (w : World) : Term → Prop where
  | var (h : w i = .plain j) : Plain w (.var i)
  | app : Plain w f → Robust w u → Plain w (.app f u)

theorem Plain.ren (h : Plain w m) (hr : Map w v r) : Plain v (rename r m) := by
  induction h with
  | var e => exact .var ((hr _).trans e)
  | app _ k ih => exact .app ih (Point.ren k hr)

theorem Plain.inert (h : Plain w m) : Point Inert w m := by
  intro s hs
  induction h with
  | @var i j e =>
    have v := hs i
    rw [e] at v
    rw [subst,show s i = .var j from v]
    exact variable_inert _
  | app _ k ih => exact ih.apply (k s hs)

theorem Robust.app_fun (h : Robust w (.app f u)) : Robust w f :=
  fun s hs => sn_fun (h s hs)

theorem Robust.app_arg (h : Robust w (.app f u)) : Robust w u :=
  fun s hs => sn_arg (h s hs)

/-- One head step whose discarded argument is robust. -/
inductive Back (w : World) : Term → Term → Prop where
  | beta (b) : Robust w u → Back w (.app (.lam b) u) (inst b u)
  | left : Back w f g → Back w (.app f u) (.app g u)

theorem Back.head (h : Back w m n) : Head m n := by
  induction h with
  | beta => exact .beta _ _
  | left _ ih => exact .left ih

theorem Back.ren (h : Back w m n) (hr : Map w v r) : Back v (rename r m) (rename r n) := by
  induction h with
  | @beta u b hu =>
    have e : rename r (inst b u) = inst (rename (upRen r) b) (rename r u) := by
      simp only [inst,rename_subst,subst_rename]
      congr 1
      funext i
      cases i <;> rfl
    rw [e]
    exact .beta _ (Point.ren hu hr)
  | left _ ih => exact .left ih

theorem Back.expands (h : Back w m n) (hs : Fits w s) :
    Ordinary.Expands (subst s m) (subst s n) := by
  induction h with
  | @beta u b hu =>
    have e := Head.unique ((Head.beta b u).sub s) (Head.beta (subst (lift s) b) (subst s u))
    rw [e]
    exact Ordinary.root _ (ordinary_complete (hu s hs))
  | left _ ih => exact ih.liftApp _

structure Good (P : Pred) : Prop where
  robust : ∀ ⦃w m⦄, P w m → Robust w m
  plain : ∀ ⦃w m⦄, Plain w m → P w m
  ren : ∀ ⦃w v r m⦄, Map w v r → P w m → P v (rename r m)
  back : ∀ ⦃w m n⦄, Back w m n → P w n → P w m

theorem good_point (a : Ty) : Good (Point (Real a)) where
  robust _ _ h s hs := (h s hs).strong
  plain _ _ h s hs := (h.inert s hs).real a
  ren _ _ _ _ hr h := h.ren hr
  back _ _ _ step h s hs := (h s hs).expand (step.expands hs)

theorem Good.arrow (a : Good P) (b : Good Q) : Good (Arrow P Q) where
  robust := by
    intro w f h s hs
    have x : P (shift w (.plain 0)) (.var 0) := a.plain (.var rfl)
    have k := b.robust (h (Map.shifted _ _) x) _ (hs.push (x := .plain 0) (u := .var 0) rfl)
    rw [subst,realize_push] at k
    exact sn_fun k
  plain _ _ h _ _ hr _ u := b.plain (.app (h.ren hr) (a.robust u))
  ren _ _ _ _ hr h := h.ren hr
  back _ _ _ step h _ _ hr _ u := b.back (.left (step.ren hr)) (h hr u)

def Sem (v : Nat → Pred) : Ty → Pred
  | .atom i => v i
  | .arr a b => Arrow (Sem v a) (Sem v b)
  | .meet a b => fun w m => Sem v a w m ∧ Sem v b w m

theorem good_sem (hv : ∀ i, Good (v i)) (a : Ty) : Good (Sem v a) := by
  induction a with
  | atom i => exact hv i
  | arr _ _ ia ib => exact ia.arrow ib
  | meet _ _ ia ib =>
    exact {
      robust := fun _ _ h => ia.robust h.1
      plain := fun _ _ h => ⟨ia.plain h,ib.plain h⟩
      ren := fun _ _ _ _ hr h => ⟨ia.ren hr h.1,ib.ren hr h.2⟩
      back := fun _ _ _ e h => ⟨ia.back e h.1,ib.back e h.2⟩ }

def Valid (E : Theory) (v : Nat → Pred) :=
  ∀ ⦃a b⦄, (a,b) ∈ E → Sem v a = Sem v b

theorem Valid.congr (h : Valid E v) (e : Equal E a b) : Sem v a = Sem v b := by
  induction e with
  | given k => exact h k
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | arr _ _ ih ik | meet _ _ ih ik => simp only [Sem,ih,ik]

theorem Valid.fundamental (h : Valid E v) (hv : ∀ i, Good (v i)) (t : Has E g m a)
    (s : Nat → Term) (env : ∀ i, Sem v (g i) w (s i)) : Sem v a w (subst s m) := by
  induction t generalizing w s with
  | var _ i => exact env i
  | @lam a g m b _ ih =>
    intro z r hr u hu
    have inner := ih (w := z) (extend s r u) (by
      intro i
      cases i with
      | zero => exact hu
      | succ i => exact (good_sem hv _).ren hr (env i))
    apply (good_sem hv b).back (.beta _ ((good_sem hv a).robust hu))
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
  | conv _ e ih => rw [← h.congr e]; exact ih s env

theorem Valid.safe (h : Valid E v) (hv : ∀ i, Good (v i)) : Safe E := by
  intro g m a t
  have k := h.fundamental hv t (w := Name.plain) Term.var
    (fun i => (good_sem hv _).plain (.var rfl))
  have r := (good_sem hv _).robust k Term.var (fun _ => rfl)
  simpa only [subst_var] using r

end FrontierResearch.Marker
