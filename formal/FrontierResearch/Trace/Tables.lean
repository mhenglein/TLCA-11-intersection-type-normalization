import OneRedex.Controls

/-! A finite table instance compiles to one fixed equation. Order the input
slots from innermost to outermost, as in de Bruijn contexts. -/
namespace FrontierResearch.Trace

/-- Nonempty intersection. Index 0 is the innermost binder of a subject. -/
abbrev Bundle (α : Type) := α × List α

def entries (xs : Bundle α) := xs.1 :: xs.2

def combine (f : α → Ty) (xs : Bundle α) : Ty :=
  xs.2.foldr (fun x t => Ty.meet (f x) t) (f xs.1)

abbrev Demand := Bundle (Nat × Nat)

inductive Slot where
  | mark (role : Nat)
  | stop (labels : Bundle Nat)
  | grow (rows : Bundle (Demand × Nat))
  | move (rows : Bundle (Nat × Nat × Nat))

structure Instance where
  slots : List Slot
  goal : Demand

def n := Ty.atom 0
def N := Ty.meet n (.arr n n)
def H := Ty.arr N n
def Y := Ty.meet (.arr H H) (.arr N N)
def K := Ty.meet (.arr (.arr Y H) H) (.arr (.arr Y N) N)
def W := Ty.meet (.arr Y (.arr H H))
  (.meet (.arr (.arr H N) (.arr H N)) (.arr Y (.arr N N)))

def role (i : Nat) := Ty.atom (2*i+1)
def label (i : Nat) := Ty.atom (2*i+2)

def demand (xs : Demand) :=
  combine (fun p => .arr (role p.1) (label p.2)) xs

def symbolic : Slot → Ty
  | .mark i => role i
  | .stop xs => combine label xs
  | .grow xs => combine (fun p => .arr (demand p.1) (label p.2)) xs
  | .move xs => combine (fun p => .arr (role p.1) (.arr (label p.2.1) (label p.2.2))) xs

def actual : Slot → Ty
  | .mark _ => Y
  | .stop _ => H
  | .grow _ => K
  | .move _ => W

def curry (f : Slot → Ty) (xs : List Slot) (a : Ty) :=
  xs.foldl (fun t x => Ty.arr (f x) t) a

def T (s : Instance) := curry symbolic s.slots (demand s.goal)
def U (s : Instance) := curry actual s.slots (.arr Y N)
def equations (s : Instance) : Theory := [(T s, .meet (T s) (U s))]

/-- A single program must pass every test at a fork. No branching on the role. -/
inductive Code where
  | stop (i : Nat)
  | grow (i : Nat) (child : Code)
  | move (i j : Nat) (child : Code)

inductive Checks : List Slot → Code → Nat → Prop where
  | stop : g[i]? = some (.stop xs) → a ∈ entries xs → Checks g (.stop i) a
  | grow : g[i]? = some (.grow xs) → (ds,a) ∈ entries xs →
      (∀ p ∈ entries ds, Checks (.mark p.1 :: g) child p.2) → Checks g (.grow i child) a
  | move : g[i]? = some (.move xs) → g[j]? = some (.mark r) → (r,b,a) ∈ entries xs →
      Checks g child b → Checks g (.move i j child) a

def Accepts (s : Instance) :=
  ∃ c, ∀ p ∈ entries s.goal, Checks (.mark p.1 :: s.slots) c p.2

def term : Code → Term
  | .stop i => .var i
  | .grow i child => .app (.var i) (.lam (term child))
  | .move i j child => .app (.app (.var i) (.var j)) (term child)

end FrontierResearch.Trace
