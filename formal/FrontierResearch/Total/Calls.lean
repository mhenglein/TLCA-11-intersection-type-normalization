import FrontierResearch.Total.Syntax

namespace FrontierResearch.Total
open FrontierResearch Counter Counter.Coding Cube Bracket SNDiag Suffix

def composeTerm : Term := .lam (.lam (.lam (.app (.var 1) (.app (.var 2) (.var 0)))))
def precompose (u f : Term) : Term := .app (.app composeTerm u) f

def compCase (b : Bool) : Ty :=
  Ty.arr (.arr (mark 0 b) (mark 1 b))
    (.arr (.arr (mark 1 b) (mark 2 b))
      (.arr (mark 0 b) (mark 2 b)))

theorem comp_case (b : Bool) : Has E g composeTerm (compCase b) := by
  let k := push (mark 0 b) (push (.arr (mark 1 b) (mark 2 b))
    (push (.arr (mark 0 b) (mark 1 b)) g))
  have u : Has E k (.var 2) (.arr (mark 0 b) (mark 1 b)) := .var _ _
  have f : Has E k (.var 1) (.arr (mark 1 b) (mark 2 b)) := .var _ _
  have x : Has E k (.var 0) (mark 0 b) := .var _ _
  exact .lam (.lam (.lam (.app f (.app u x))))

theorem comp_typed : Has E g composeTerm comp :=
  .pair (comp_case false) (comp_case true)

theorem tree_typed (t : Tree) (g : Ctx) :
    Has (rules t) g t.term (node im) := by
  apply t.typed_in im g
  intro e he
  exact List.mem_append.mpr
    (Or.inr (List.mem_append.mpr
      (Or.inr (List.mem_append.mpr (Or.inr he)))))

theorem z_typed (g : Ctx) : Has (rules t) g z.term (node 1) := by
  apply z.typed_in 1 g
  intro e he
  exact List.mem_append.mpr
    (Or.inr (List.mem_append.mpr (Or.inl he)))

theorem u_typed (g : Ctx) : Has (rules t) g u.term (node iu) := by
  apply u.typed_in iu g
  intro e he
  exact List.mem_append.mpr
    (Or.inr (List.mem_append.mpr
      (Or.inr (List.mem_append.mpr (Or.inl he)))))

theorem conv_include (h : Has E g m a) (e : includeTy a b ∈ E) :
    Has E g m b := .right (.conv h (.given e))

theorem root_mem (t : Tree) : includeTy (node im) (node 0) ∈ rules t :=
  List.mem_append.mpr (Or.inl List.mem_cons_self)

theorem comp_mem (t : Tree) :
    includeTy comp (.arr (node iu) (.arr (node 0) (node 0))) ∈ rules t :=
  List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ List.mem_cons_self))

theorem fun_mem (t : Tree) :
    includeTy (node 0) (.arr (node 1) (.atom 0)) ∈ rules t :=
  List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem t_zero (t : Tree) (g : Ctx) :
    Has (rules t) g t.term (node 0) := by
  exact conv_include (tree_typed t g) (root_mem t)

theorem comp_convert (t : Tree) (g : Ctx) :
    Has (rules t) g composeTerm
      (.arr (node iu) (.arr (node 0) (node 0))) := by
  exact conv_include (comp_typed (E := rules t) (g := g)) (comp_mem t)

theorem t_fun (t : Tree) (g : Ctx) :
    Has (rules t) g t.term (.arr (node 1) (.atom 0)) := by
  exact conv_include (t_zero t g) (fun_mem t)

def tower : Nat → Term → Term
  | 0, f => f
  | n+1, f => tower n (precompose u.term f)

def iter : Nat → Term → Term → Term
  | 0, u, z => z
  | n+1, u, z => .app u (iter n u z)

theorem tower_typed (t : Tree) (g : Ctx) (f : Term)
    (hf : Has (rules t) g f (node 0)) :
    ∀ n, Has (rules t) g (tower n f) (node 0) := by
  intro n
  induction n generalizing g f with
  | zero => exact hf
  | succ n ih =>
    apply ih (f := precompose u.term f)
    exact .app (.app (comp_convert t g) (u_typed g)) hf

theorem tower_fun (t : Tree) (g : Ctx) (n : Nat) :
    Has (rules t) g (tower n t.term) (.arr (node 1) (.atom 0)) :=
  conv_include (tower_typed t g t.term (t_zero t g) n) (fun_mem t)

theorem comp_steps (u f x : Term) :
    Steps (.app (precompose u f) x) (.app f (.app u x)) := by
  unfold precompose composeTerm
  apply Steps.cons (.left (.left (.beta _ _)))
  apply Steps.cons (.left (.beta _ _))
  apply Steps.cons (.beta _ _)
  simpa [inst, subst, lift, one, upRen, rename, subst_rename, subst_subst] using
    (Steps.refl (.app f (.app u x)))

theorem iter_steps (n : Nat) (f : Term) (x : Term) :
    Steps (.app (tower n f) x) (.app f (iter n u.term x)) := by
  induction n generalizing f x with
  | zero => exact .refl _
  | succ n ih =>
    apply Steps.trans (ih (f := precompose u.term f) (x := x))
    apply comp_steps

theorem iter_eq_num : ∀ n, iter n u.term z.term = (translate (num n)).term := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change Term.app u.term (iter n u.term z.term) =
      Term.app u.term (translate (num n)).term
    rw [ih]

theorem controls (t : Tree) :
    tower 0 t.term = t.term ∧
    iter 0 u.term z.term = z.term ∧
    iter 1 u.term z.term = (translate (num 1)).term := by
  exact ⟨rfl, rfl, iter_eq_num 1⟩

theorem calls (t : Tree) (h : FiniteSafe (rules t)) (n : Nat) :
    Strong (.app t.term (translate (num n)).term) := by
  have safe : Safe (rules t) := (finite_iff _).mp h
  have typed : Has (rules t) (fun _ => .atom 0)
      (.app (tower n t.term) z.term) (.atom 0) :=
    .app (tower_fun t _ n) (z_typed _)
  have sn := safe typed
  have path := iter_steps n t.term z.term
  rw [iter_eq_num] at path
  exact strong_of_steps path sn

end FrontierResearch.Total
