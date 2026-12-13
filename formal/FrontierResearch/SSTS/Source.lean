import FrontierResearch.Extract.Equivalence

/-! The source problem is SSTS01 in the Rocq Library of Undecidability.
The word length is positive but not part of the input. -/
namespace FrontierResearch.SSTS
open Trace

abbrev Rule := (Nat × Nat) × (Nat × Nat)
abbrev Rules := List Rule
abbrev Word := List Nat

inductive Step (R : Rules) : Word → Word → Prop where
  | rewrite {a b c d : Nat} (u v : Word) : ((a,b),(c,d)) ∈ R →
      Step R (u ++ a :: b :: v) (u ++ c :: d :: v)

inductive Steps (R : Rules) : Word → Word → Prop where
  | refl : Steps R w w
  | cons : Step R w v → Steps R v z → Steps R w z

def SSTS01 (R : Rules) : Prop :=
  ∃ n, Steps R (List.replicate (n+1) 0) (List.replicate (n+1) 1)

/- Roles and labels have separate namespaces in the compiler. -/
abbrev D := 0
abbrev L := 1
abbrev Rgt := 2

abbrev P := 0
abbrev M := 1
abbrev Z := 2
abbrev guardLabel := 3
def sym (i : Nat) := i + 4

def alphabet (R : Rules) := 0 :: 1 :: R.flatMap (fun r => [r.2.1,r.2.2])

abbrev Growth := Trace.Bundle (Demand × Nat)
abbrev Motion := Trace.Bundle (Nat × Nat × Nat)

def expand : Growth :=
  ((((L,P),[(D,Z)]),Z), [(((Rgt,M),[]),P), (((D,M),[]),M)])

def start : Growth :=
  ((((D,guardLabel),[]),Z), [(((D,sym 0),[]),P), (((D,sym 0),[]),M)])

def motion (R : Rules) (t : Rule) : Motion :=
  ((D,guardLabel,guardLabel),
    (L,sym t.2.1,sym t.1.1) :: (Rgt,sym t.2.2,sym t.1.2) ::
    (alphabet R).map (fun a => (D,sym a,sym a)))

def finish : Trace.Bundle Nat := (guardLabel,[sym 1])

def ops (R : Rules) : List Slot :=
  [.grow expand,.grow start,.stop finish,.mark D,.mark L,.mark Rgt] ++
  R.map (fun t => .move (motion R t))

def instanceOf (R : Rules) : Instance := ⟨ops R,((D,P),[(D,Z)])⟩

theorem covered (R : Rules) : Probe.Covered (instanceOf R) := by
  intro xs r b a h k
  have h : ∃ t ∈ R, motion R t = xs := by simpa [instanceOf,ops] using h
  obtain ⟨t,_,rfl⟩ := h
  simp [motion,entries] at k
  rcases k with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨_,_,rfl,_,_⟩ <;>
    simp [instanceOf,ops]

theorem grow_op (h : Slot.grow xs ∈ ops R) : xs = expand ∨ xs = start := by
  simpa [ops] using h

theorem move_op (h : Slot.move xs ∈ ops R) : ∃ t ∈ R, motion R t = xs := by
  simpa [ops] using h

theorem stop_op (h : Slot.stop xs ∈ ops R) : xs = finish := by
  simpa [ops] using h

theorem guard_role (h : (r,b,guardLabel) ∈ entries (motion R t)) :
    r = D ∧ b = guardLabel := by
  simpa [motion,entries,sym,guardLabel] using h

theorem symbol_row (h : (r,b,sym a) ∈ entries (motion R t)) :
    (r = L ∧ b = sym t.2.1 ∧ a = t.1.1) ∨
    (r = Rgt ∧ b = sym t.2.2 ∧ a = t.1.2) ∨
    (r = D ∧ b = sym a ∧ a ∈ alphabet R) := by
  simp [motion,entries,sym,guardLabel] at h
  rcases h with h|h|⟨z,hz,e,f,g⟩
  · exact .inl h
  · exact .inr (.inl h)
  · subst z
    exact .inr (.inr ⟨e.symm,f.symm,hz⟩)

end FrontierResearch.SSTS
