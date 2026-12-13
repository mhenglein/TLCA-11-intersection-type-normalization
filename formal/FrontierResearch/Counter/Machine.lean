/-! Finite register programs. No assumption about the computability of Lean functions. -/
namespace FrontierResearch.Counter

abbrev Regs := Nat → Nat

inductive Op where
  | inc | dec | zero
  deriving DecidableEq, Repr

abbrev Edge := Nat × Op × Nat × Nat
abbrev Program := List Edge

def enabled : Op → Nat → Prop
  | .inc, _ => True
  | .dec, n => 0 < n
  | .zero, n => n = 0

def value : Op → Nat → Nat
  | .inc, n => n+1
  | .dec, n => n-1
  | .zero, n => n

def put (s : Regs) (r x : Nat) : Regs := fun j => if j = r then x else s j

def update (s : Regs) (o : Op) (r : Nat) := put s r (value o (s r))

inductive Runs (P : Program) : Nat → Regs → Prop where
  | done : Runs P 0 s
  | step : (p,o,r,q) ∈ P → enabled o (s r) → Runs P q (update s o r) → Runs P p s

def input (n : Nat) : Regs := fun i => if i = 0 then n else 0

def Accept (P : Program) (n : Nat) := Runs P 1 (input n)

/-- In the body of iteration, register 0 is the accumulator, 1 the index,
and the original arguments move up by two. -/
def args (s : Regs) (i a : Nat) : Regs
  | 0 => a
  | 1 => i
  | k+2 => s k

def iterate (b : Regs → Nat) (s : Regs) (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => b (args s k (iterate b s z k))

/-- A syntax-directed certificate for primitive recursive expressions. -/
inductive Prim : (Regs → Nat) → Prop where
  | lit (n : Nat) : Prim (fun _ => n)
  | arg (i : Nat) : Prim (fun s => s i)
  | succ : Prim f → Prim (fun s => f s + 1)
  | loop : Prim n → Prim z → Prim b → Prim (fun s => iterate b s (z s) (n s))

end FrontierResearch.Counter
