import FrontierResearch.Guarded.Singleton
import OneRedex.Effective

/-! A positive return to an instance in any context, including under binders.
The occurrence is raw syntax. Its own free indices can refer to the binders
around it. No subject reduction assumption is used. -/
namespace FrontierResearch.Loops
open Effective

inductive Inside : Term → Term → Prop where
  | here : Inside m m
  | left : Inside m f → Inside m (.app f u)
  | right : Inside m u → Inside m (.app f u)
  | body : Inside m b → Inside m (.lam b)

def Repeats (t : Term) : Prop :=
  ∃ u v, ∃ σ : Nat → Term, Step t u ∧ Steps u v ∧ Inside (subst σ t) v

def Witness (E : Theory) : Prop :=
  ∃ g m a t, Has E g m a ∧ Steps m t ∧ Repeats t

/-- Carry the outer substitution down to the selected occurrence. -/
theorem Inside.sub (h : Inside m n) (s : Nat → Term) :
    ∃ r, Inside (subst r m) (subst s n) := by
  induction h generalizing s with
  | here => exact ⟨s,.here⟩
  | left _ ih => obtain ⟨r,k⟩ := ih s; exact ⟨r,.left k⟩
  | right _ ih => obtain ⟨r,k⟩ := ih s; exact ⟨r,.right k⟩
  | body _ ih => obtain ⟨r,k⟩ := ih (lift s); exact ⟨r,.body k⟩

theorem Inside.step (h : Inside m n) (e : Step m t) :
    ∃ p, Step n p ∧ Inside t p := by
  induction h with
  | here => exact ⟨_,e,.here⟩
  | left _ ih => obtain ⟨_,k,v⟩ := ih; exact ⟨_,.left k,.left v⟩
  | right _ ih => obtain ⟨_,k,v⟩ := ih; exact ⟨_,.right k,.right v⟩
  | body _ ih => obtain ⟨_,k,v⟩ := ih; exact ⟨_,.lam k,.body v⟩

theorem Inside.bound (h : Inside m n) (b : stops k n = true) : stops k m = true := by
  induction k generalizing n m with
  | zero => contradiction
  | succ _ ih =>
    apply stops_succ.mpr
    intro t e
    obtain ⟨p,step,i⟩ := h.step e
    exact ih i (stops_succ.mp b p step)

theorem bound_after (p : Steps m n) (b : stops k m = true) : stops k n = true := by
  induction p with
  | refl => exact b
  | cons e _ ih =>
    apply ih
    cases k with
    | zero => contradiction
    | succ j => exact Effective.raise (stops_succ.mp b _ e) (Nat.le_succ j)

theorem substituted (p : Steps m n) (s : Nat → Term) :
    Steps (subst s m) (subst s n) := by
  induction p with
  | refl => exact .refl _
  | cons e _ ih => exact .cons (subst_step e s) ih

/-- The bound descends even when the substitution changes at every lap. -/
theorem Repeats.unbounded (h : Repeats t) (k : Nat) (s : Nat → Term) :
    stops k (subst s t) ≠ true := by
  obtain ⟨u,v,σ,e,path,occ⟩ := h
  induction k generalizing s with
  | zero => exact Bool.false_ne_true
  | succ j ih =>
    intro bound
    have b := stops_succ.mp bound _ (subst_step e s)
    obtain ⟨r,found⟩ := occ.sub s
    have bad := found.bound (bound_after (substituted path s) b)
    rw [subst_subst] at bad
    exact ih _ bad

theorem Repeats.diverges (h : Repeats t) : ¬ Strong t := by
  intro st
  obtain ⟨k,b⟩ := strong_iff.mp st
  apply h.unbounded k Term.var
  rwa [subst_var]

theorem sound (h : Witness E) : ¬ FiniteSafe E := by
  rintro safe
  obtain ⟨_,_,_,_,typed,path,rep⟩ := h
  exact rep.diverges (strong_of_steps path ((finite_iff E).mp safe typed))

theorem of_cycle (h : ReachesCycle E) : Witness E := by
  obtain ⟨g,m,a,t,u,ty,p,edge,back⟩ := h
  exact ⟨g,m,a,t,ty,p,u,t,Term.var,edge,back,by rw [subst_var]; exact .here⟩

theorem strict : Witness Guarded.single ∧ ¬ ReachesCycle Guarded.single := by
  refine ⟨⟨_,_,_,_,Guarded.single_start,.refl _,_,_,Term.var,Guarded.start_step,.refl _,?_⟩,
    Guarded.singleton_separation.2.2⟩
  rw [subst_var]
  exact .right .here

theorem covered (h : Probe.Covered s) :
    Witness (Trace.equations s) ↔ ¬ FiniteSafe (Trace.equations s) := by
  refine ⟨sound,fun bad => of_cycle (covered_unsafe_cycle_iff h |>.mp ?_)⟩
  exact fun safe => bad ((finite_iff _).mpr safe)

end FrontierResearch.Loops
