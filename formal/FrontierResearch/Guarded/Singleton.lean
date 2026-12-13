import FrontierResearch.Guarded.Separation

/-! The auxiliary three-equation theory handles preservation. Typings in
the singleton transfer into that theory, but we need no converse. -/
namespace FrontierResearch.Guarded

def A := Ty.meet X (.arr X q)
def single : Theory := [incl (.arr A r) A]

theorem single_start : Has single guardCtx start q := by
  have x : Has single (push A guardCtx) (.var 0) A := .var _ _
  have h : Has single (push A guardCtx) (.var 1) (.arr q r) := .var _ _
  have t : Has single guardCtx delta (.arr A r) :=
    .lam (.app h (.app (.right x) (.left x)))
  have u : Has single guardCtx delta A :=
    useIncl (a := .arr A r) List.mem_cons_self t
  exact .app (.right u) (.left u)

theorem single_equation : Equal rules (.arr A r) (.meet (.arr A r) A) := by
  have xa : Equal rules X A := .given (by simp [rules,incl,A])
  have ar := Equal.arr xa (Equal.refl r)
  have e : Equal rules (.arr X r) (.meet (.arr X r) X) := .given List.mem_cons_self
  exact .trans ar.symm (.trans e (.meet ar xa))

theorem transfer_equal (e : Equal single a b) : Equal rules a b := by
  induction e with
  | @given a b e =>
    obtain ⟨rfl,rfl⟩ : a = .arr A r ∧ b = .meet (.arr A r) A := by
      simpa only [single,incl,List.mem_singleton,Prod.mk.injEq] using e
    exact single_equation
  | refl => exact .refl _
  | symm _ k => exact .symm k
  | trans _ _ l k => exact .trans l k
  | arr _ _ l k => exact .arr l k
  | meet _ _ l k => exact .meet l k

theorem transfer_typing (t : Has single g m a) : Has rules g m a := by
  induction t with
  | var => exact .var _ _
  | lam _ h => exact .lam h
  | app _ _ h k => exact .app h k
  | pair _ _ h k => exact .pair h k
  | left _ h => exact .left h
  | right _ h => exact .right h
  | conv _ e h => exact .conv h (transfer_equal e)

/-- Even one equation of the shape used by the table compiler suffices.
It need not be the output of a covered table. -/
theorem singleton_separation :
    single.length = 1 ∧ ¬ FiniteSafe single ∧ ¬ ReachesCycle single := by
  refine ⟨rfl,fun h => start_diverges ((finite_iff single).mp h single_start),?_⟩
  rintro ⟨g,m,a,n,p,t,stem,edge,back⟩
  exact no_cycle ⟨g,m,a,n,p,transfer_typing t,stem,edge,back⟩

end FrontierResearch.Guarded
