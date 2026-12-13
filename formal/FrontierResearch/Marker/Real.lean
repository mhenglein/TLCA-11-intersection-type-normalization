import FrontierResearch.Complete
import FrontierResearch.Trace.Tables

/-! A real input is an ordinary raw term. We only need backwards closure along
the function spine. The equation-free typing used for inertness is auxiliary. -/
namespace FrontierResearch.Marker

def Inert (m : Term) := ∀ a, ∃ g, Has [] g m a

theorem variable_inert (i : Nat) : Inert (.var i) :=
  fun a => ⟨fun _ => a,.var _ _⟩

theorem Inert.strong (h : Inert m) : Strong m := by
  obtain ⟨_,t⟩ := h (.atom 0)
  exact empty_safe t

theorem Inert.apply (h : Inert f) (k : Strong u) : Inert (.app f u) := by
  obtain ⟨g,a,t⟩ := ordinary_complete k
  intro b
  obtain ⟨γ,v⟩ := h (.arr a b)
  exact ⟨merge γ g,.app (v.change (merge_l _ _ _)) (t.change (merge_r _ _ _))⟩

theorem Inert.expand (h : Inert n) (e : Ordinary.Expands m n) : Inert m := by
  obtain ⟨k,expand⟩ := e
  intro a
  obtain ⟨g,t⟩ := h a
  exact ⟨merge k g,expand (merge_l _ _ _) (t.change (merge_r _ _ _))⟩

theorem sn_fun (h : Strong (.app f u)) : Strong f := by
  obtain ⟨_,_,t⟩ := ordinary_complete h
  obtain ⟨_,_,k,_⟩ := t.inputs
  exact empty_safe k

theorem sn_arg (h : Strong (.app f u)) : Strong u := by
  obtain ⟨_,_,t⟩ := ordinary_complete h
  obtain ⟨_,_,_,k⟩ := t.inputs
  exact empty_safe k

def Real : Ty → Term → Prop
  | .atom _, m => Inert m
  | .arr a b, m => ∀ u, Real a u → Real b (.app m u)
  | .meet a b, m => Real a m ∧ Real b m

theorem bounds (a : Ty) :
    (∀ m, Inert m → Real a m) ∧ (∀ m, Real a m → Strong m) := by
  induction a with
  | atom => exact ⟨fun _ h => h,fun _ h => Inert.strong h⟩
  | meet _ _ ia ib =>
    exact ⟨fun m h => ⟨ia.1 m h,ib.1 m h⟩, fun m h => ia.2 m h.1⟩
  | arr _ _ ia ib =>
    exact ⟨fun _ h u hu => ib.1 _ (h.apply (ia.2 _ hu)),
      fun _ h => sn_fun (ib.2 _ (h _ (ia.1 _ (variable_inert 0))))⟩

theorem Inert.real (h : Inert m) (a : Ty) : Real a m := (bounds a).1 m h
theorem Real.strong (h : Real a m) : Strong m := (bounds a).2 m h

theorem Real.expand (h : Real a n) (e : Ordinary.Expands m n) : Real a m := by
  induction a generalizing m n with
  | atom => exact Inert.expand h e
  | meet _ _ ia ib => exact ⟨ia h.1 e, ib h.2 e⟩
  | arr _ _ _ ib => exact fun u hu => ib (h u hu) (e.liftApp u)

theorem real_N : Real Trace.N m ↔ Inert m :=
  ⟨fun h => h.1, fun h => h.real _⟩

/-- A single head contraction, with no steps inside arguments or lambda bodies. -/
inductive Head : Term → Term → Prop where
  | beta (b u) : Head (.app (.lam b) u) (inst b u)
  | left : Head f g → Head (.app f u) (.app g u)

theorem Head.expands (h : Head m n) (sn : Strong m) : Ordinary.Expands m n := by
  induction h with
  | beta => exact Ordinary.root _ (ordinary_complete (sn_arg sn))
  | left _ ih => exact (ih (sn_fun sn)).liftApp _

theorem Head.step (h : Head m n) : Step m n := by
  induction h with
  | beta => exact .beta _ _
  | left _ ih => exact .left ih

theorem Head.sub (h : Head m n) (s : Nat → Term) : Head (subst s m) (subst s n) := by
  induction h with
  | beta b u =>
    have e : subst s (inst b u) = inst (subst (lift s) b) (subst s u) := by
      simp only [inst,subst_subst]
      congr 1
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        simp only [one,subst,lift,subst_rename]
        exact (subst_var _).symm
    rw [e]
    exact .beta _ _
  | left _ ih => exact .left ih

theorem Head.ren (h : Head m n) (r : Nat → Nat) : Head (rename r m) (rename r n) := by
  simpa only [subst_vars] using h.sub (fun i => .var (r i))

theorem Head.unique (h : Head m n) (k : Head m p) : n = p := by
  induction h generalizing p with
  | beta => cases k with
    | beta => rfl
    | left v => cases v
  | left h ih =>
    cases k with
    | beta => cases h
    | left v => rw [ih v]

end FrontierResearch.Marker
