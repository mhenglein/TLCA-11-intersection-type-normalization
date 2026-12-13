import FrontierResearch.Fan.Trees
import FrontierResearch.Total.Syntax

namespace FrontierResearch.Total
open Cube Cube.Fan SNDiag Bracket

abbrev numeral (n : Nat) : Term := (translate (num n)).term

/-- These slots are internal to the semantics. No numeral atom has to
be printed, and the index need not be bounded by any tree size. -/
def digit (n : Nat) := Ty.atom (16*n+14)
def test (n : Nat) := Ty.arr (digit n) (.atom 0)

def demands (v : Nat → Term) (i : Nat) (a : Ty) : Prop :=
  (i = 15 ∧ ∃ n, a = test n) ∨
  (i % 16 = 14 ∧ Requests (numeral (i/16)) a) ∨
  (i % 16 = 15 ∧ i ≠ 15 ∧ Requests (v (i/16)) a)

theorem digit_level (n : Nat) : tier (digit n) = 1 := by
  simp only [tier,digit,level]
  repeat first | omega | split

theorem simple (h : Requests m a) : tier a = 0 := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact paint_tier _

noncomputable def model (v : Nat → Term) : World where
  asks := demands v
  lower := by
    rintro i t (⟨rfl,n,rfl⟩|⟨e,p⟩|⟨e,h,p⟩)
    · unfold test
      rw [tier,digit_level]; decide
    · rw [simple p]; unfold level; repeat first | omega | split
    · rw [simple p]; unfold level; repeat first | omega | split
  unmarked := by
    rintro i t (⟨rfl,_⟩|⟨e,_⟩|⟨e,_,_⟩)
    · decide
    · unfold level; repeat first | omega | split
    · unfold level; repeat first | omega | split
  job := jobs
  bounded _ _ := unpack_low _

theorem rich_model (v) : Rich (model v) := plentiful rfl

theorem at_node (v) (h : 0 < j) : Profile (model v) (node j) (v j) := by
  refine ⟨16*j+15,rfl,fun a => ?_⟩
  change demands v _ _ ↔ _
  simp only [demands,show (16*j+15)%16 = 15 by omega,show 16*j+15 ≠ 15 by omega,
    show (16*j+15)/16 = j by omega]
  simp [show 16*j ≠ 0 by omega]

theorem at_digit (v) (n : Nat) : Profile (model v) (digit n) (numeral n) := by
  refine ⟨16*n+14,rfl,fun a => ?_⟩
  change demands v _ _ ↔ _
  simp only [demands,show (16*n+14)%16 = 14 by omega,show 16*n+14 ≠ 15 by omega,
    show (16*n+14)/16 = n by omega]
  simp

theorem at_root : (model v).asks 15 a ↔ ∃ n, a = test n := by
  change demands v 15 a ↔ _
  simp [demands]

theorem root_at (v) (n) : Leq (model v) (node 0) (test n) :=
  Leq.request (at_root.mpr ⟨n,rfl⟩) bare_arrow

theorem to_root (ds : List Ty) (h : ∀ n, Leq (model v) a (chain ds (test n))) :
    Leq (model v) a (chain ds (node 0)) := by
  apply Leq.collect ds (i := 15) ⟨test 0,at_root.mpr ⟨0,rfl⟩⟩
  intro t p
  obtain ⟨n,rfl⟩ := at_root.mp p
  exact h n

end FrontierResearch.Total
