import FrontierResearch.Complete

/-! One fixed family of tests for all theories. Generate type tables with
two sorts. Only a head can occur on the left of a product. -/
namespace FrontierResearch

abbrev Family := Theory → Table

inductive SortTag | head | full

inductive Basis : Nat → SortTag → Family → Prop where
  | coord (i : Nat) : i < k → Basis k .head (fun E => project E i)
  | apply : Basis k .head X → Basis k .full Y →
      Basis k .head (fun E => product E (X E) (Y E))
  | includeHead : Basis k .head X → Basis k .full X
  | bind : Basis (k+1) .full X → Basis k .full (fun E => curry E (X E))

def unitColumn (E : Theory) := curry E (project E 0)

def AcceptsUnit (X : Family) (E : Theory) : Prop :=
  ∃ a b, X E (fun _ => .atom 0) (.arr a b) ∧ unitColumn E (fun _ => .atom 0) a

/-- Only inspect one column, one fixed right input and the full tables at
arity zero. There are no terms, reductions or typing judgments in the test. -/
def IdentityTest (E : Theory) : Prop :=
  ∀ X, Basis 0 .full X → AcceptsUnit X E → AcceptsUnit X []

def profile (m : Term) : Family := fun E => table E m

private theorem coord_eq (i) : profile (.var i) = fun E => project E i :=
  funext fun E => table_var E i

private theorem lam_eq (m) : profile (.lam m) = fun E => curry E (profile m E) :=
  funext fun E => table_lam E m

private theorem app_eq (f u) :
    profile (.app f u) = fun E => product E (profile f E) (profile u E) :=
  funext fun E => table_app E f u

theorem Basis.realize (d : Basis k tag X) :
    ∃ m, X = profile m ∧ width m ≤ k ∧ (∀ n, ¬ Step m n) ∧
      (tag = .head → ∀ b, m ≠ .lam b) := by
  induction d with
  | coord i lt =>
    exact ⟨.var i, (coord_eq _).symm, lt, (by intro _ s; cases s), by intro _ _ h; cases h⟩
  | apply _ _ ih iu =>
    obtain ⟨f,rfl,wf,nf,head⟩ := ih
    obtain ⟨u,rfl,wu,nu,_⟩ := iu
    refine ⟨.app f u, (app_eq _ _).symm, Nat.max_le.mpr ⟨wf,wu⟩, ?_, by intro _ _ h; cases h⟩
    intro n step
    cases step with
    | beta => exact head rfl _ rfl
    | left s => exact nf _ s
    | right s => exact nu _ s
  | includeHead _ ih =>
    obtain ⟨m,h,w,n,_⟩ := ih
    exact ⟨m,h,w,n,by intros; contradiction⟩
  | bind _ ih =>
    obtain ⟨m,rfl,w,n,_⟩ := ih
    refine ⟨.lam m,(lam_eq _).symm,by simp only [width]; omega,?_,by intros; contradiction⟩
    intro _ st
    cases st with
    | lam s => exact n _ s

theorem basis_of_normal (m : Term) (w : width m ≤ k) (nf : ∀ n, ¬ Step m n) :
    Basis k .full (profile m) ∧ ((∀ b, m ≠ .lam b) → Basis k .head (profile m)) := by
  induction m generalizing k with
  | var i =>
    rw [coord_eq]
    have h : Basis k .head (fun E => project E i) := .coord i w
    exact ⟨.includeHead h,fun _ => h⟩
  | lam b ih =>
    have l := ih (k := k+1) (by simp only [width] at w; omega) (fun _ s => nf _ (.lam s))
    rw [lam_eq]
    exact ⟨.bind l.1,fun no => False.elim (no b rfl)⟩
  | app f u ih iu =>
    have p := Nat.max_le.mp w
    have l := ih p.1 (fun _ s => nf _ (.left s))
    have r := iu p.2 (fun _ s => nf _ (.right s))
    have ne : ∀ b, f ≠ .lam b := by
      rintro b rfl
      exact nf _ (.beta b u)
    have h := Basis.apply (l.2 ne) r.1
    rw [app_eq]
    exact ⟨.includeHead h,fun _ => h⟩

/-- No member of the testing family starts with an empty ordinary table. -/
theorem Basis.ordinary (d : Basis 0 .full X) :
    ∃ t, X [] (fun _ => .atom 0) t := by
  obtain ⟨m,rfl,w,nf,_⟩ := d.realize
  obtain ⟨g,a,h⟩ := ordinary_complete (m := m) (.intro _ fun n s => (nf n s).elim)
  exact ⟨a,h.restrict _ (by intro i hi; omega)⟩

theorem accepts_iff (w : width m = 0) (E : Theory) :
    AcceptsUnit (profile m) E ↔ Typed E (.app m (.lam (.var 0))) := by
  have u : unitColumn E = table E (.lam (.var 0)) := by
    rw [table_lam, table_var]; rfl
  unfold AcceptsUnit
  rw [u]
  constructor
  · rintro ⟨a,b,hf,hi⟩
    exact ⟨_,_,.app hf hi⟩
  · rintro ⟨g,t,h⟩
    have restricted := h.restrict (fun _ => .atom 0) (by simp [width,w])
    exact restricted.inputs

end FrontierResearch
