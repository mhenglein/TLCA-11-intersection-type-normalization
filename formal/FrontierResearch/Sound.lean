import FrontierResearch.Rules
import FrontierResearch.Candidates

namespace FrontierResearch

def cap (a b : Candidate) : Candidate where
  holds m := a.holds m ∧ b.holds m
  strong h := a.strong h.1
  reduce s h := ⟨a.reduce s h.1, b.reduce s h.2⟩
  expand_neutral n k := ⟨a.expand_neutral n (fun m s => (k m s).1),
                          b.expand_neutral n (fun m s => (k m s).2)⟩
  renamed h r := ⟨a.renamed h.1 r, b.renamed h.2 r⟩

def denote (v : Nat → Candidate) : Ty → Candidate
  | .atom n => v n
  | .arr a b => arrow (denote v a) (denote v b)
  | .meet a b => cap (denote v a) (denote v b)

def Models (E : Theory) (v : Nat → Candidate) : Prop :=
  ∀ ⦃a b⦄, (a,b) ∈ E → denote v a = denote v b

theorem Equal.denote_eq (eq : Equal E a b) (model : Models E v) :
    denote v a = denote v b := by
  induction eq with
  | given h => exact model h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | arr _ _ ih ik => simp only [denote, ih, ik]
  | meet _ _ ih ik => simp only [denote, ih, ik]

theorem Has.fundamental (t : Has E g m a) (model : Models E v)
    (s : Nat → Term) (env : ∀ i, (denote v (g i)).holds (s i)) :
    (denote v a).holds (subst s m) := by
  induction t generalizing s with
  | var _ i => exact env i
  | lam _ ih =>
    apply abstraction
    intro r u hu
    apply ih
    intro i
    cases i with
    | zero => exact hu
    | succ i => exact Candidate.renamed _ (env i) r
  | app _ _ ih iu => exact application (ih s env) (iu s env)
  | pair _ _ ih ik => exact ⟨ih s env, ik s env⟩
  | left _ ih => exact (ih s env).1
  | right _ ih => exact (ih s env).2
  | conv _ eq ih => rw [← eq.denote_eq model]; exact ih s env

theorem Models.safe (model : Models E v) : Safe E := by
  intro g m a t
  have h := t.fundamental model Term.var (fun i => Candidate.variable _ i)
  rw [subst_var] at h
  exact Candidate.strong _ h

theorem empty_safe : Safe [] :=
  Models.safe (v := fun _ => base) (by intro a b h; cases h)

end FrontierResearch
