import FrontierResearch.Extract.Equivalence

namespace FrontierResearch.Degree
open Trace
variable {α : Type}

/-- The head is the seed at the very end of the intersection.
The remaining entries appear outside it, in order. -/
def unpack (f : Ty → α) : Ty → Trace.Bundle α
  | .meet a b => let x := unpack f b; (x.1, f a :: x.2)
  | t => (f t, [])

theorem unpack_combine (g : α → Ty) (f : Ty → α)
    (base : ∀ x, unpack f (g x) = (x,[])) (inv : ∀ x, f (g x) = x)
    (xs : Trace.Bundle α) : unpack f (combine g xs) = xs := by
  rcases xs with ⟨x,l⟩
  induction l with
  | nil => exact base x
  | cons y l ih =>
    change unpack f (.meet (g y) (combine g (x,l))) = _
    rw [unpack,ih,inv]

def index : Ty → Nat
  | .atom i => (i-1)/2
  | _ => 0

@[simp] theorem index_role (i : Nat) : index (role i) = i := by
  rw [role,index]; omega

@[simp] theorem index_label (i : Nat) : index (label i) = i := by
  rw [label,index]; omega

def readPair : Ty → Nat × Nat
  | .arr a b => (index a,index b)
  | _ => (0,0)

def readGrow : Ty → Demand × Nat
  | .arr a b => (unpack readPair a,index b)
  | _ => (((0,0),[]),0)

def readMove : Ty → Nat × Nat × Nat
  | .arr a (.arr b c) => (index a,index b,index c)
  | _ => (0,0,0)

@[simp] theorem readDemand (ds : Demand) : unpack readPair (demand ds) = ds := by
  apply unpack_combine
  · rintro ⟨a,b⟩; simp [unpack,readPair]
  · rintro ⟨a,b⟩; simp [readPair]

def readSlot (t u : Ty) : Slot :=
  if u = Y then .mark (index t)
  else if u = H then .stop (unpack index t)
  else if u = K then .grow (unpack readGrow t)
  else .move (unpack readMove t)

theorem read_slot (x : Slot) : readSlot (symbolic x) (actual x) = x := by
  cases x with
  | mark i => simp [readSlot,symbolic,actual]
  | stop xs =>
    rw [symbolic,readSlot,actual,if_neg (by decide),if_pos rfl]
    congr 1
    exact unpack_combine _ _ (fun a => by
      change (index (label a),[]) = (a,[])
      rw [index_label]) index_label _
  | grow xs =>
    rw [symbolic,readSlot,actual,if_neg (by decide),if_neg (by decide),if_pos rfl]
    congr 1
    apply unpack_combine
    · rintro ⟨a,b⟩; simp [unpack,readGrow]
    · rintro ⟨a,b⟩; simp [readGrow]
  | move xs =>
    rw [symbolic,readSlot,actual,if_neg (by decide),if_neg (by decide),if_neg (by decide)]
    congr 1
    apply unpack_combine
    · rintro ⟨a,b,c⟩; simp [unpack,readMove]
    · rintro ⟨a,b,c⟩; simp [readMove]

def snoc (s : Instance) (x : Slot) : Instance := ⟨s.slots ++ [x],s.goal⟩

/-- The last actual arrow ends in N, a meet. Every other arrow ends in an arrow. -/
def peel : Ty → Ty → Instance
  | .arr t a, .arr u (.arr b c) => snoc (peel a (.arr b c)) (readSlot t u)
  | a, _ => ⟨[],unpack readPair a⟩

theorem peel_curry (xs : List Slot) (a b c : Ty) :
    peel (Trace.curry symbolic xs a) (Trace.curry actual xs (.arr b c)) =
      ⟨(peel a (.arr b c)).slots ++ xs,(peel a (.arr b c)).goal⟩ := by
  induction xs generalizing a b c with
  | nil => simp [Trace.curry]
  | cons x xs ih =>
    change peel (Trace.curry symbolic xs (.arr (symbolic x) a))
      (Trace.curry actual xs (.arr (actual x) (.arr b c))) = _
    rw [ih,peel,read_slot]
    simp [snoc]

def parse : Theory → Instance
  | [(a,.meet _ b)] => peel a b
  | _ => ⟨[],((0,0),[])⟩

theorem roundtrip (s : Instance) : parse (equations s) = s := by
  change peel (Trace.curry symbolic s.slots (demand s.goal))
    (Trace.curry actual s.slots (.arr Y N)) = s
  rw [peel_curry]
  have h : peel (demand s.goal) (.arr Y N) = ⟨[],s.goal⟩ := by
    have stop (t : Ty) : peel t (.arr Y N) = ⟨[],unpack readPair t⟩ := by
      cases t <;> rfl
    rw [stop,readDemand]
  rw [h]; rfl

end FrontierResearch.Degree
