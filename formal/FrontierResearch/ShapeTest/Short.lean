import FrontierResearch.ShapeTest.Equation
import OneRedex.Depth

/-! A second proof for the same singleton. An auxiliary term indexes a
candidate for the actual subject. Only the subject has to normalize. -/
namespace FrontierResearch.ShapeTest.Short

/-- All candidates contain these terms. -/
def least := intersect base id

private theorem collect (P : Prop) (xs : List Term)
    (h : ∀ t ∈ xs, P ∨ least.holds t) : P ∨ ∀ t ∈ xs, least.holds t := by
  induction xs with
  | nil => exact .inr (by simp)
  | cons t ts ih =>
    rcases h t List.mem_cons_self with p | ht
    · exact .inl p
    rcases ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) with p | rest
    · exact .inl p
    exact .inr (by simp only [List.forall_mem_cons]; exact ⟨ht,rest⟩)

/-- Allow every SN term when P holds. Finite branching avoids deciding P. -/
def allow (P : Prop) : Candidate where
  holds t := Strong t ∧ (P ∨ least.holds t)
  strong := And.left
  reduce s h := ⟨h.1.inv s, h.2.imp_right (least.reduce s)⟩
  renamed h r := ⟨strong_rename h.1 r, h.2.imp_right (fun k => least.renamed k r)⟩
  expand_neutral := by
    intro t neutral next
    refine ⟨.intro _ (fun u s => (next u s).1), ?_⟩
    have h := collect P (Effective.next t) fun u hu => (next u (Effective.mem_next.mp hu)).2
    exact h.imp_right fun k => least.expand_neutral neutral fun u s => k u (Effective.mem_next.mpr s)

/-- The auxiliary computation reaches a bare variable with no arguments. -/
inductive Hit : Term → List Term → Prop where
  | var : Hit (.var i) []
  | app : Hit f (u :: xs) → Hit (.app f u) xs
  | lam : Hit (inst t u) xs → Hit (.lam t) (u :: xs)

theorem hit_app : Hit (.app f u) xs ↔ Hit f (u :: xs) :=
  ⟨fun h => by cases h; assumption, .app⟩

def isMeet : Ty → Prop
  | .meet _ _ => True
  | _ => False

/-- The bit for a written meet changes only the extra condition on an arrow.
The candidate arrow still tests *all* renamings of the actual function. -/
def read : Ty → Term → Candidate
  | .atom 0, m => allow (Hit m [])
  | .atom (_+1), _ => least
  | .meet a z, m => cap (read a m) (read z m)
  | .arr a z, m => cap (intersect ident fun x => arrow (read a x) (read z (.app m x)))
      (allow (isMeet a → ¬ Hit m []))

/-- Test agreement must include stacks supplied by enclosing applications. -/
theorem observe (a : Ty) (e : ∀ xs, Hit m xs ↔ Hit n xs) : read a m = read a n := by
  induction a generalizing m n with
  | atom i => cases i <;> simp only [read, e []]
  | meet _ _ l r => simp only [read,l e,r e]
  | arr _ _ _ r =>
    have app (x) : read _ (.app m x) = read _ (.app n x) :=
      r (fun xs => by rw [hit_app,hit_app,e])
    simp only [read,app,e []]

/-- Keep the actual D argument and test both arrows with the same variable. -/
theorem probe (h : (read H m).holds f) (r : Nat → Nat) (hu : (read D x).holds u) :
    least.holds (.app (rename r f) u) := by
  have su := (read D x).strong hu
  have hp : (read p (.var 0)).holds u := ⟨su,.inl .var⟩
  -- An input from the least candidate also belongs to the entire domain of D.
  have hf : (read F (.var 0)).holds u :=
    ⟨fun y => ⟨su, fun s v hv => (hu.1 y).2 s v (hv _)⟩, su, .inl (fun e => False.elim e)⟩
  have one := (h.1.1 (.var 0)).2 r u hp
  have two := (h.2.1 (.var 0)).2 r u hf
  rcases one.2 with hit | q
  · exact two.2.2.resolve_left fun guard => guard trivial hit
  · exact q

theorem accepts (h : (read H m).holds f) : (read V m).holds f := by
  have sn := (read H m).strong h
  exact ⟨fun _ => ⟨sn,fun r _ hu => probe h r hu _⟩, sn, .inl (fun e => False.elim e)⟩

private theorem candidate_eq (a b : Candidate) (h : a.holds = b.holds) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem respects (e : Equal exampleE a z) : isMeet a = isMeet z ∧ read a = read z := by
  induction e with
  | given h =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    refine ⟨rfl, ?_⟩
    funext m
    exact candidate_eq _ _ (funext fun _ => propext ⟨fun h => ⟨h,accepts h⟩, And.left⟩)
  | refl _ => exact ⟨rfl,rfl⟩
  | symm _ h => exact ⟨h.1.symm,h.2.symm⟩
  | trans _ _ l r => exact ⟨l.1.trans r.1,l.2.trans r.2⟩
  | arr _ _ l r => exact ⟨rfl,funext fun _ => by simp only [read,l.1,l.2,r.2]⟩
  | meet _ _ l r => exact ⟨rfl,funext fun _ => by simp only [read,l.2,r.2]⟩

/-- The auxiliary substitution q is independent of the subject substitution s. -/
theorem interpret (t : Has exampleE g m a) (q s : Nat → Term)
    (env : ∀ i, (read (g i) (q i)).holds (s i)) :
    (read a (subst q m)).holds (subst s m) := by
  induction t generalizing q s with
  | var _ i => exact env i
  | @lam a g t z _ ih =>
    have body (x : Term) :
        (arrow (read a x) (read z (.app (.lam (subst (lift q) t)) x))).holds (subst s (.lam t)) := by
      have eq : inst (subst (lift q) t) x = subst (extend q id x) t := by
        rw [inst,subst_subst]
        congr 1
        funext i
        cases i with
        | zero => rfl
        | succ i => simp only [extend,lift,subst_rename,one]; exact subst_vars _ _
      rw [observe z (n := inst (subst (lift q) t) x)
        (fun xs => hit_app.trans ⟨fun h => by cases h; assumption, .lam⟩),eq]
      apply abstraction
      intro r u hu
      apply ih
      intro i
      cases i with
      | zero => exact hu
      | succ i => simp only [extend,rename_id]; exact Candidate.renamed _ (env i) r
    exact ⟨body,(body ident).1,.inl (fun _ h => by cases h)⟩
  | app _ _ f u => exact application ((f q s env).1 _) (u q s env)
  | pair _ _ l r => exact ⟨l q s env,r q s env⟩
  | left _ ih => exact (ih q s env).1
  | right _ ih => exact (ih q s env).2
  | conv _ e ih => rw [← (respects e).2]; exact ih q s env

theorem safe : FiniteSafe exampleE := by
  apply (finite_iff _).mpr
  intro g m a t
  have h := interpret t Term.var Term.var (fun i => Candidate.variable _ i)
  rw [subst_var] at h
  exact Candidate.strong _ h

theorem separation :
    exampleE.length = 1 ∧ FiniteSafe exampleE ∧ ¬ ∃ v, Models exampleE v :=
  ⟨rfl,safe,no_model⟩

theorem union_unsafe :
    FiniteSafe exampleE ∧ FiniteSafe [idem] ∧ ¬ FiniteSafe ([idem] ++ exampleE) :=
  ⟨safe,idem_safe,augmented_unsafe⟩

/-- The union types the closed call in the empty context. Only the call
is assigned a type here. Its reduct already has a self-step. -/
theorem union_loop :
    FiniteSafe exampleE ∧ FiniteSafe [idem] ∧ width call = 0 ∧
    Has ([idem] ++ exampleE) (lookup []) call b ∧ Step call omegaTerm ∧ Step omegaTerm omegaTerm :=
  ⟨safe,idem_safe,rfl,typed_call _,call_reduces,loop⟩

/-- The probe changes the tests applied to u. It cannot transport D itself. -/
theorem index_matters : (read D ident).holds d ∧ ¬ (read D (.var 0)).holds d := by
  have body (x) : (arrow (read (.meet b (.arr b b)) x) least).holds d := by
    rw [← subst_var d]
    apply abstraction
    intro _ v h
    exact application (h.2.1 x) h.1
  refine ⟨⟨body,(body ident).1,.inl (fun _ k => by cases k)⟩, fun h => ?_⟩
  have q : least.holds d := h.2.2.resolve_left fun guard => guard trivial .var
  exact not_strong_omega (application (q (arrow base base)) (q base))

end FrontierResearch.ShapeTest.Short
