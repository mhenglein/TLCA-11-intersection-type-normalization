import OneRedex.Terms

/-! The lower bound is entirely untyped. F need not be closed and the
destination can be any normal form. -/
namespace FrontierResearch

theorem normal_ident : Normal ident := by
  intro _ h
  cases h with
  | lam s => cases s

theorem Normal.strong (h : Normal x) : Strong x :=
  .intro _ fun y s => (h y s).elim

/-- Normalization in zero, one or two contractions, at arbitrary positions. -/
def WithinTwo (x : Term) : Prop :=
  Normal x ∨ ∃ y, Step x y ∧ (Normal y ∨ ∃ z, Step y z ∧ Normal z)

private def OnlyId : Term → Prop
  | .var _ => True
  | .lam b => OnlyId b
  | .app f u => OnlyId f ∧ OnlyId u ∧ (∀ b, f = .lam b → b = .var 0)

/-- Substitution into a normal form can create redexes only where a
variable in function position was replaced by I. -/
private theorem introduced (n : Normal m) (s : Nat → Term)
    (ok : ∀ i, s i = ident ∨ ∃ j, s i = .var j) : OnlyId (subst s m) := by
  induction m generalizing s with
  | var i =>
    rw [subst]
    rcases ok i with e | ⟨j,e⟩ <;> rw [e] <;> trivial
  | lam b ih =>
    apply ih (fun _ h => n _ (.lam h))
    intro i
    cases i with
    | zero => exact .inr ⟨0,rfl⟩
    | succ i =>
      rcases ok i with e | ⟨j,e⟩
      · left; rw [lift,e]; rfl
      · right; exact ⟨j+1,by rw [lift,e]; rfl⟩
  | app f u ih iu =>
    refine ⟨ih (fun _ h => n _ (.left h)) s ok, iu (fun _ h => n _ (.right h)) s ok, ?_⟩
    intro b eq
    cases f with
    | lam => exact (n _ (.beta _ _)).elim
    | app => contradiction
    | var i =>
      rw [subst] at eq
      rcases ok i with e | ⟨_,e⟩
      · exact Term.lam.inj (eq.symm.trans e)
      · rw [e] at eq; contradiction

/-- If contracting an identity call finishes the whole term, there was
no other redex. Disjoint redexes survive, as do redexes in its argument. -/
private theorem unique_finish (st : Step x y) (h : OnlyId x) (n : Normal y) :
    ∀ z, Step x z → z = y := by
  induction st with
  | beta b u =>
    have e := h.2.2 b rfl
    subst b
    intro z k
    cases k with
    | beta => rfl
    | left s => exact (normal_ident _ s).elim
    | right s => exact (n _ s).elim
  | lam _ ih =>
    intro z k
    cases k with
    | lam s => exact congrArg Term.lam (ih h (fun _ st => n _ (.lam st)) _ s)
  | left step ih =>
    intro z k
    cases k with
    | beta b =>
      have e := h.2.2 b rfl
      subst b
      exact (normal_ident _ step).elim
    | left s => exact congrArg (fun t => Term.app t _) (ih h.1 (fun _ st => n _ (.left st)) _ s)
    | right s => exact (n _ (.right s)).elim
  | right _ ih =>
    intro z k
    cases k with
    | beta => exact (n _ (.beta _ _)).elim
    | left s => exact (n _ (.left s)).elim
    | right s => exact congrArg (Term.app _) (ih h.2.1 (fun _ st => n _ (.right st)) _ s)

theorem two_steps_force_strong (nf : Normal f) (fast : WithinTwo (.app f ident)) :
    Strong (.app f ident) := by
  rcases fast with n | ⟨y,first,rest⟩
  · exact n.strong
  cases first with
  | left s => exact (nf _ s).elim
  | right s => exact (normal_ident _ s).elim
  | beta b =>
    have only : OnlyId (inst b ident) := by
      apply introduced (fun _ st => nf _ (.lam st))
      intro i
      cases i with
      | zero => exact .inl rfl
      | succ i => exact .inr ⟨i,rfl⟩
    apply Acc.intro
    intro y step
    cases step with
    | left s => exact (nf _ s).elim
    | right s => exact (normal_ident _ s).elim
    | beta =>
      rcases rest with n | ⟨z,s,n⟩
      · exact n.strong
      · exact .intro _ fun w k => (unique_finish s only n w k).symm ▸ n.strong

end FrontierResearch
