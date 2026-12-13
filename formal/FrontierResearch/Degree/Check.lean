import FrontierResearch.Degree.Inverse

namespace FrontierResearch.Degree
open Trace

def marks : Slot → Option Nat
  | .mark r => some r
  | _ => none

def moves : Slot → Option (Trace.Bundle (Nat × Nat × Nat))
  | .move rows => some rows
  | _ => none

def grows : Slot → Option (Trace.Bundle (Demand × Nat))
  | .grow rows => some rows
  | _ => none

def stops : Slot → Option (Trace.Bundle Nat)
  | .stop rows => some rows
  | _ => none

theorem mem_map {α : Type} (g : List Slot) (k : α → Slot) (f : Slot → Option α)
    (h : ∀ x y, f x = some y ↔ x = k y) (a : α) :
    a ∈ g.filterMap f ↔ k a ∈ g := by
  simp [List.mem_filterMap,h]

@[simp] theorem mem_marks (g : List Slot) (r : Nat) :
    r ∈ g.filterMap marks ↔ Slot.mark r ∈ g :=
  mem_map g Slot.mark marks (by intro x y; cases x <;> simp [marks]) r
@[simp] theorem mem_moves (g : List Slot) (xs) :
    xs ∈ g.filterMap moves ↔ Slot.move xs ∈ g :=
  mem_map g Slot.move moves (by intro x y; cases x <;> simp [moves]) xs
@[simp] theorem mem_grows (g : List Slot) (xs) :
    xs ∈ g.filterMap grows ↔ Slot.grow xs ∈ g :=
  mem_map g Slot.grow grows (by intro x y; cases x <;> simp [grows]) xs
@[simp] theorem mem_stops (g : List Slot) (xs) :
    xs ∈ g.filterMap stops ↔ Slot.stop xs ∈ g :=
  mem_map g Slot.stop stops (by intro x y; cases x <;> simp [stops]) xs

def covered (s : Instance) : Bool :=
  (s.slots.filterMap moves).all fun xs =>
    (entries xs).all fun row => (s.slots.filterMap marks).contains row.1

theorem coverage (s : Instance) : covered s = true ↔ Probe.Covered s := by
  simp only [covered,List.all_eq_true,List.contains_iff_mem,mem_moves,mem_marks]
  constructor
  · intro h xs r b a m n; exact h xs m (r,b,a) n
  · rintro h xs m ⟨r,b,a⟩ n; exact h m n

def member (E : Theory) : Bool :=
  decide (E = equations (parse E)) && covered (parse E)

theorem image (E : Theory) :
    member E = true ↔ ∃ s, E = equations s ∧ Probe.Covered s := by
  rw [member,Bool.and_eq_true,decide_eq_true_eq,coverage]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨s,rfl,cov⟩; rw [roundtrip]; exact ⟨rfl,cov⟩

/-- Grow runs the same child at every demand. Move reads one common index. -/
def check : Code → List Slot → Nat → Bool
  | .stop i, g, a => (g[i]?.toList.filterMap stops).any (fun xs => (entries xs).contains a)
  | .grow i c, g, a => (g[i]?.toList.filterMap grows).any fun xs =>
      (entries xs).any fun row => row.2 == a &&
        (entries row.1).all fun p => check c (.mark p.1 :: g) p.2
  | .move i j c, g, a => (g[i]?.toList.filterMap moves).any fun xs =>
      (g[j]?.toList.filterMap marks).any fun r =>
        (entries xs).any fun row =>
          row.1 == r && row.2.2 == a && check c g row.2.1

theorem checked (c : Code) (g : List Slot) (a : Nat) :
    check c g a = true ↔ Checks g c a := by
  induction c generalizing g a with
  | stop i =>
    simp only [check,List.any_eq_true,mem_stops,Option.mem_toList,List.contains_iff_mem]
    constructor
    · rintro ⟨xs,h,m⟩; exact .stop h m
    · intro h; cases h with | stop h m => exact ⟨_,h,m⟩
  | grow i c ih =>
    simp only [check,List.any_eq_true,mem_grows,Option.mem_toList,Bool.and_eq_true,
      beq_iff_eq,List.all_eq_true,ih]
    constructor
    · rintro ⟨xs,h,⟨ds,b⟩,m,e,k⟩
      change b = a at e
      subst b; exact .grow h m k
    · intro h; cases h with | grow h m k => exact ⟨_,h,_,m,rfl,k⟩
  | move i j c ih =>
    simp only [check,List.any_eq_true,mem_moves,mem_marks,Option.mem_toList,
      Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨xs,h,r,k,⟨l,b,d⟩,m,⟨er,ea⟩,t⟩
      change l = r at er
      change d = a at ea
      subst l; subst d; exact .move h k m t
    · intro h; cases h with | move h k m t => exact ⟨_,h,_,k,_,m,⟨rfl,rfl⟩,t⟩

def accepts (s : Instance) (c : Code) : Bool :=
  (entries s.goal).all fun p => check c (.mark p.1 :: s.slots) p.2

theorem accepts_iff (s : Instance) : (∃ c, accepts s c = true) ↔ Accepts s := by
  simp only [accepts,List.all_eq_true,checked,Accepts]

end FrontierResearch.Degree
