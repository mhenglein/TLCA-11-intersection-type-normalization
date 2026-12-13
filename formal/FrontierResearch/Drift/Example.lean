import FrontierResearch.Loops.Check

/-! An infinite computation with a changing argument. The obstruction is
specific to the starting subject, even if it is typed. -/
namespace FrontierResearch.Drift
open Effective Loops

def F : Term := .lam (.lam (.app (.app (.var 0) (.lam (.var 2))) (.var 0)))
def call (u : Term) : Term := .app (.app F u) F

def seed : Nat → Term
  | 0 => ident
  | n+1 => .lam (seed n)

def pause (n : Nat) : Term := .lam (.app (.app (.var 0) (seed (n+1))) (.var 0))
def first (n : Nat) := call (seed n)
def second (n : Nat) := Term.app (pause n) F

@[simp] theorem seed_ren (n : Nat) (r : Nat → Nat) : rename r (seed n) = seed n := by
  induction n generalizing r <;> simp_all [seed,ident,rename,upRen]

@[simp] theorem seed_sub (n : Nat) (s : Nat → Term) : subst s (seed n) = seed n := by
  induction n generalizing s <;> simp_all [seed,ident,subst,lift]

@[simp] theorem seed_next (n : Nat) : next (seed n) = [] := by
  induction n <;> simp_all [seed,ident,next]

theorem first_next (n : Nat) : next (first n) = [second n] := by
  simp [first,call,F,second,pause,seed,next,root,inst,subst,lift,one]

theorem second_next (n : Nat) : next (second n) = [first (n+1)] := by
  simp [first,call,F,second,pause,next,root,inst,subst,one]

inductive Orbit : Term → Nat → Prop where
  | start (n) : Orbit (first n) (2*n)
  | mid (n) : Orbit (second n) (2*n+1)

theorem Orbit.next_state (h : Orbit m i) : ∃ u, Step m u ∧ ∀ z, Step m z → Orbit z (i+1) := by
  cases h with
  | start n =>
    simp only [← mem_next,first_next,List.mem_singleton]
    exact ⟨_,rfl,fun _ e => e.symm ▸ .mid n⟩
  | mid n =>
    simp only [← mem_next,second_next,List.mem_singleton]
    rw [show 2*n+1+1 = 2*(n+1) by omega]
    exact ⟨_,rfl,fun _ e => e.symm ▸ .start (n+1)⟩

theorem Orbit.progress (p : Steps m t) (h : Orbit m i) : ∃ j, i ≤ j ∧ Orbit t j := by
  induction p generalizing i with
  | refl => exact ⟨_,Nat.le_refl _,h⟩
  | cons e _ ih =>
    obtain ⟨_,_,all⟩ := h.next_state
    obtain ⟨j,le,jt⟩ := ih (all _ e)
    exact ⟨j,Nat.le_trans (Nat.le_succ i) le,jt⟩

theorem Orbit.diverges (h : Orbit m i) : ¬ Strong m := by
  intro sn
  induction sn generalizing i with
  | intro _ _ ih =>
    obtain ⟨u,e,all⟩ := h.next_state
    exact ih u e (all _ e)

def depth : Term → Nat
  | .lam b => depth b + 1
  | _ => 0

theorem seed_depth (n) : depth (seed n) = n+1 := by
  induction n <;> simp_all [depth,seed,ident]

def rank : Term → Nat
  | .app (.app _ u) _ => 2*(depth u - 1)
  | .app (.lam (.app (.app _ u) _)) _ => 2*(depth u - 2)+1
  | _ => 0

theorem Orbit.index (h : Orbit m i) : rank m = i := by
  cases h <;> simp [first,call,second,pause,rank,seed_depth]

theorem Orbit.closed (h : Orbit m i) (s : Nat → Term) : subst s m = m := by
  cases h <;> simp [first,call,second,pause,F,subst,lift,rename]

private theorem at_root (p : Inside m (.app f u)) (d : ¬ Strong m)
    (hf : stops 2 f = true) (hu : stops 2 u = true) : m = .app f u := by
  cases p with
  | here => rfl
  | left h => exact (d (strong_iff.mpr ⟨2,h.bound hf⟩)).elim
  | right h => exact (d (strong_iff.mpr ⟨2,h.bound hu⟩)).elim

theorem Orbit.root_only (h : Orbit m i) (p : Inside t m) (d : ¬ Strong t) : t = m := by
  cases h with
  | start n =>
    refine at_root p d ?_ (by decide)
    simp [stops,next,root,F,inst,subst,lift,one]
  | mid n =>
    refine at_root p d ?_ (by decide)
    simp [stops,next,root,pause]

theorem Orbit.no_repeat (h : Orbit m i) : ¬ Repeats m := by
  rintro ⟨u,v,s,e,p,occ⟩
  obtain ⟨_,_,all⟩ := h.next_state
  obtain ⟨j,le,later⟩ := Orbit.progress p (all _ e)
  rw [h.closed s] at occ
  have eq := later.root_only occ h.diverges
  have a := h.index
  have b := later.index
  rw [eq,b] at a
  omega

/-- No state on any path has a return, even at a subterm. -/
theorem escaping : ¬ Strong (call ident) ∧
    ∀ t u, Steps (call ident) t → Inside u t → ¬ Repeats u := by
  refine ⟨(Orbit.start 0).diverges,?_⟩
  intro t u p inside rep
  obtain ⟨_,_,h⟩ := Orbit.progress p (.start 0)
  rw [h.root_only inside rep.diverges] at rep
  exact h.no_repeat rep

theorem parameter : Repeats (call (.var 0)) :=
  ⟨_,_,fun _ => .lam (.var 1),.left (.beta _ _),.cons (.beta _ _) (.refl _),.here⟩

/-- The template itself is typable, even if conversion loses types after a step. -/
theorem generalize_call (ty : Has E g (call u) a) : Witness E := by
  obtain ⟨_,_,tf,_⟩ := ty.inputs
  obtain ⟨b,_,_,tu⟩ := tf.inputs
  have real : Realizes E g (fun _ => u) (fun _ => b) := fun _ => tu
  obtain ⟨k,h,_⟩ := ty.inverse (m := call (.var 0)) rfl real
  exact ⟨k,_,a,_,h,.refl _,parameter⟩

def fTree : Derivation :=
  let abs := fun b => Derivation.conv (.arr o o) (.lam b) (.symm .given)
  let app := fun f u => Derivation.app o (.conv o f .given) u
  abs (abs (app (app .var (abs .var)) .var))

def callTree : Derivation :=
  let i := Derivation.conv (.arr o o) (.lam .var) (.symm .given)
  let app := fun f u => Derivation.app o (.conv o f .given) u
  app (app fTree i) fTree

theorem inhabited : Has bad (lookup []) (call ident) o ∧ Witness bad := by
  have h : Has bad (lookup []) (call ident) o := callTree.sound (by decide)
  exact ⟨h,generalize_call h⟩

end FrontierResearch.Drift
