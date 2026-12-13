import OneRedex.Rules

/-! Finite evidence for the two inductive judgements. Every field is data.
The checkers work backwards, so there is no search for intermediate types. -/
namespace FrontierResearch.Effective

inductive Conversion where
  | given
  | refl
  | symm (p : Conversion)
  | trans (middle : Ty) (p q : Conversion)
  | arr (p q : Conversion)
  | meet (p q : Conversion)

def Conversion.check (E : Theory) : Conversion → Ty → Ty → Bool
  | .given, a, b => decide ((a,b) ∈ E)
  | .refl, a, b => decide (a = b)
  | .symm p, a, b => p.check E b a
  | .trans t p q, a, b => p.check E a t && q.check E t b
  | .arr p q, .arr a c, .arr b d => p.check E a b && q.check E c d
  | .meet p q, .meet a c, .meet b d => p.check E a b && q.check E c d
  | _, _, _ => false

theorem Conversion.sound (p : Conversion) (h : p.check E a b = true) : Equal E a b := by
  induction p generalizing a b with
  | given => exact .given (of_decide_eq_true h)
  | refl => obtain rfl := of_decide_eq_true (p := a = b) h; exact .refl _
  | symm _ ih => exact .symm (ih h)
  | trans t _ _ ih ik =>
    simp only [check, Bool.and_eq_true] at h
    exact .trans (ih h.1) (ik h.2)
  | arr _ _ ih ik =>
    cases a <;> cases b <;> simp [check] at h
    exact .arr (ih h.1) (ik h.2)
  | meet _ _ ih ik =>
    cases a <;> cases b <;> simp [check] at h
    exact .meet (ih h.1) (ik h.2)

theorem conversion_iff : Equal E a b ↔ ∃ p : Conversion, p.check E a b = true := by
  refine ⟨fun h => ?_, fun ⟨p,h⟩ => p.sound h⟩
  induction h with
  | given e => exact ⟨.given, decide_eq_true e⟩
  | refl a => exact ⟨.refl, decide_eq_true rfl⟩
  | symm _ ih => obtain ⟨p,h⟩ := ih; exact ⟨.symm p,h⟩
  | trans _ _ ih ik =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨q,k⟩ := ik
    exact ⟨.trans _ p q, Bool.and_eq_true_iff.mpr ⟨h,k⟩⟩
  | arr _ _ ih ik =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨q,k⟩ := ik
    exact ⟨.arr p q, Bool.and_eq_true_iff.mpr ⟨h,k⟩⟩
  | meet _ _ ih ik =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨q,k⟩ := ik
    exact ⟨.meet p q, Bool.and_eq_true_iff.mpr ⟨h,k⟩⟩

inductive Derivation where
  | var
  | lam (body : Derivation)
  | app (domain : Ty) (fn arg : Derivation)
  | pair (p q : Derivation)
  | left (other : Ty) (p : Derivation)
  | right (other : Ty) (p : Derivation)
  | conv (source : Ty) (p : Derivation) (e : Conversion)

def Derivation.check (E : Theory) : Derivation → Ctx → Term → Ty → Bool
  | .var, g, .var i, a => decide (g i = a)
  | .lam p, g, .lam m, .arr a b => p.check E (push a g) m b
  | .app a p q, g, .app f u, b => p.check E g f (.arr a b) && q.check E g u a
  | .pair p q, g, m, .meet a b => p.check E g m a && q.check E g m b
  | .left b p, g, m, a => p.check E g m (.meet a b)
  | .right a p, g, m, b => p.check E g m (.meet a b)
  | .conv a p e, g, m, b => p.check E g m a && e.check E a b
  | _, _, _, _ => false

theorem Derivation.sound (p : Derivation) (h : p.check E g m a = true) : Has E g m a := by
  induction p generalizing g m a with
  | var =>
    cases m <;> simp [check] at h
    subst a
    exact .var _ _
  | lam _ ih =>
    cases m <;> cases a <;> simp [check] at h
    exact .lam (ih h)
  | app _ _ _ ih ik =>
    cases m <;> simp [check] at h
    exact .app (ih h.1) (ik h.2)
  | pair _ _ ih ik =>
    cases a <;> simp [check] at h
    exact .pair (ih h.1) (ik h.2)
  | left b _ ih => exact .left (b := b) (ih h)
  | right b _ ih => exact .right (a := b) (ih h)
  | conv b _ e ih =>
    simp only [check, Bool.and_eq_true] at h
    exact .conv (ih h.1) (e.sound h.2)

theorem derivation_iff : Has E g m a ↔ ∃ p : Derivation, p.check E g m a = true := by
  refine ⟨fun h => ?_, fun ⟨p,h⟩ => p.sound h⟩
  induction h with
  | var g i => exact ⟨.var, decide_eq_true rfl⟩
  | lam _ ih => obtain ⟨p,h⟩ := ih; exact ⟨.lam p,h⟩
  | app _ _ ih ik =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨q,k⟩ := ik
    exact ⟨.app _ p q, Bool.and_eq_true_iff.mpr ⟨h,k⟩⟩
  | pair _ _ ih ik =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨q,k⟩ := ik
    exact ⟨.pair p q, Bool.and_eq_true_iff.mpr ⟨h,k⟩⟩
  | left _ ih => obtain ⟨p,h⟩ := ih; exact ⟨.left _ p,h⟩
  | right _ ih => obtain ⟨p,h⟩ := ih; exact ⟨.right _ p,h⟩
  | conv _ e ih =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨q,k⟩ := conversion_iff.mp e
    exact ⟨.conv _ p q, Bool.and_eq_true_iff.mpr ⟨h,k⟩⟩

end FrontierResearch.Effective
