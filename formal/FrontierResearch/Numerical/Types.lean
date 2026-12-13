import FrontierResearch.Counter.TypeCode

namespace FrontierResearch.Numerical
open Counter Counter.Coding

def fn (x y : Nat) := link 1 (link x y)
def cap (x y : Nat) := link 2 (link x y)

private theorem smaller (x y : Nat) : x < link x y := by unfold link; omega

/-- Auxiliary type numbers need not be canonical. Interpret every number
as a type, preserving both constructors on all numerical arguments. -/
def decode (n : Nat) : Ty :=
  let x := first (rest n)
  let y := rest (rest n)
  if _h : n = fn x y then .arr (decode x) (decode y)
  else if _k : n = cap x y then .meet (decode x) (decode y)
  else .atom (rest n)
termination_by n
decreasing_by
  · exact Nat.lt_of_lt_of_eq (Nat.lt_trans (smaller _ _) (rest_lt 1 (link x y))) _h.symm
  · exact Nat.lt_of_lt_of_eq (Nat.lt_trans (rest_lt _ _) (rest_lt 1 (link x y))) _h.symm
  · exact Nat.lt_of_lt_of_eq (Nat.lt_trans (smaller _ _) (rest_lt 2 (link x y))) _k.symm
  · exact Nat.lt_of_lt_of_eq (Nat.lt_trans (rest_lt _ _) (rest_lt 2 (link x y))) _k.symm

@[simp] theorem decode_fn (x y) : decode (fn x y) = .arr (decode x) (decode y) := by
  rw [decode]
  simp [fn]

@[simp] theorem decode_cap (x y) : decode (cap x y) = .meet (decode x) (decode y) := by
  rw [decode]
  simp [cap,fn,link_eq]

@[simp] theorem decode_ty (a) : decode (ty a) = a := by
  induction a with
  | atom i => rw [ty,decode]; simp [fn,cap,link_eq]
  | arr a b l r => change decode (fn (ty a) (ty b)) = _; rw [decode_fn,l,r]
  | meet a b l r => change decode (cap (ty a) (ty b)) = _; rw [decode_cap,l,r]

def varCode (i : Nat) := link 0 i
def lamCode (x : Nat) := link 1 x
def appCode (x y : Nat) := link 2 (link x y)

def tm : Term → Nat
  | .var i => varCode i
  | .lam x => lamCode (tm x)
  | .app x y => appCode (tm x) (tm y)

theorem tm_inj (m n : Term) (h : tm m = tm n) : m = n := by
  induction m generalizing n with
  | var i => cases n <;> simp_all [tm,varCode,lamCode,appCode,link_eq]
  | lam m ih => cases n <;> simp [tm,varCode,lamCode,appCode,link_eq] at h <;> rw [ih _ h]
  | app f u l r =>
    cases n <;> simp [tm,varCode,lamCode,appCode,link_eq] at h <;> rw [l _ h.1,r _ h.2]

end FrontierResearch.Numerical
