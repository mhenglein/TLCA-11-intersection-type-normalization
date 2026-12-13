import FrontierResearch.ShapeTest.Probe

/-! Interpret a type by its outer meet flag together with a predicate.
Arrows inspect the flag of their domain. This is deliberately a different
interpretation from the exact candidate operations in Sound.lean. -/
namespace FrontierResearch.ShapeTest
open Marker Uniform

def flag : Ty → Bool
  | .meet _ _ => true
  | _ => false

def atomTest : Nat → Pred
  | 0 => Test 0
  | 1 => Quiet
  | _ => Clean

def readTy : Ty → Pred
  | .atom i => atomTest i
  | .meet a z => fun w m => readTy a w m ∧ readTy z w m
  | .arr a z => fun w m => Arrow (readTy a) (readTy z) w m ∧ (flag a = true → Guard w m)

theorem stable_read (t : Ty) : Stable (readTy t) := by
  induction t with
  | atom i =>
    match i with
    | 0 => exact stable 0
    | 1 => exact quiet_stable
    | _+2 => exact clean_stable
  | meet _ _ l r =>
    exact {
      clean _ _ h := l.clean h.1
      quiet _ _ h := ⟨l.quiet h,r.quiet h⟩
      ren _ _ _ _ e h := ⟨l.ren e h.1,r.ren e h.2⟩
      back _ _ _ st h := ⟨l.back st h.1,r.back st h.2⟩ }
  | arr _ _ l r =>
    have ar := l.arr r
    exact {
      clean _ _ h := ar.clean h.1
      quiet _ _ h := ⟨ar.quiet h,fun _ => .quiet h⟩
      ren _ _ _ _ e h := ⟨ar.ren e h.1,fun k => (h.2 k).ren e⟩
      back _ _ _ st h := ⟨ar.back st h.1,fun k => .back st (h.2 k)⟩ }

/-- Equality of predicates alone would not suffice in the domain of an arrow. -/
def Agree (a z : Ty) := flag a = flag z ∧ readTy a = readTy z

theorem respects (ok : ∀ ⦃a z⦄, (a,z) ∈ E → Agree a z)
    (e : Equal E a z) : Agree a z := by
  induction e with
  | given h => exact ok h
  | refl _ => exact ⟨rfl,rfl⟩
  | symm _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ l r => exact ⟨l.1.trans r.1,l.2.trans r.2⟩
  | arr _ _ l r => exact ⟨rfl,by simp only [readTy,l.1,l.2,r.2]⟩
  | meet _ _ l r => exact ⟨rfl,by simp only [readTy,l.2,r.2]⟩

theorem interpret (ok : ∀ ⦃a z⦄, (a,z) ∈ E → Agree a z)
    (t : Has E g m a) (s : Nat → Term)
    (env : ∀ i, readTy (g i) w (s i)) : readTy a w (subst s m) := by
  induction t generalizing s w with
  | var _ i => exact env i
  | @lam a g m z _ ih =>
    refine ⟨?_, fun _ => .lam⟩
    intro v r hr u hu
    have inner := ih (w := v) (extend s r u) (by
      intro i
      cases i with
      | zero => exact hu
      | succ i => exact (stable_read _).ren hr (env i))
    apply (stable_read z).back (.root _ ((stable_read a).clean hu))
    have eq : inst (rename (upRen r) (subst (lift s) m)) u = subst (extend s r u) m := by
      simp only [inst,subst_rename,subst_subst]
      congr 1
      funext i
      cases i with
      | zero => rfl
      | succ i => simp only [lift,subst_rename,upRen,one,extend]; exact subst_vars _ _
    rw [eq]
    exact inner
  | app _ _ f u => exact Arrow.apply (f s env).1 (u s env)
  | pair _ _ l r => exact ⟨l s env,r s env⟩
  | left _ ih => exact (ih s env).1
  | right _ ih => exact (ih s env).2
  | conv _ e ih => rw [← (respects ok e).2]; exact ih s env

theorem safe_of_agree (ok : ∀ ⦃a z⦄, (a,z) ∈ E → Agree a z) : FiniteSafe E := by
  apply (finite_iff _).mpr
  intro g m a t
  have env : ∀ i, readTy (g i) Name.plain (.var i) :=
    fun i => (stable_read _).quiet (fun _ hs => hs i)
  have sn := (stable_read a).clean (interpret ok t _ env) Term.var (fun i => variable_inert i)
  simpa only [subst_var] using sn

end FrontierResearch.ShapeTest
