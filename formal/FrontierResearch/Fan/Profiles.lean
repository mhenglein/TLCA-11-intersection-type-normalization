import FrontierResearch.Cube.Safety

/-! Countably many requests at a single node. The object language stays Ty.
Only the interpretation may open the node at an arrow of a requested type. -/
namespace FrontierResearch.Cube.Fan

def level (i : Nat) : Nat :=
  if i = 0 then 0 else if i = 15 then 2 else if 1 ≤ i % 16 ∧ i % 16 ≤ 8 then 3 else 1

def tier : Ty → Nat
  | .atom i => level i
  | .arr a b | .meet a b => max (tier a) (tier b)

theorem paint_tier (a : Ty) : tier (paint a) = 0 := by
  induction a with
  | atom => rfl
  | arr _ _ p q | meet _ _ p q => simp only [paint,tr,tier] at *; simp [p,q]

theorem mark_tier (ok : i % 8 < 4) (b) : tier (mark i b) = 3 := by
  have k : b.toNat ≤ 1 := by cases b <;> decide
  simp only [tier,level,mark]
  repeat first | omega | split

theorem part_tier (p : Part t u) : tier u ≤ tier t := by
  induction p with
  | same => exact Nat.le_refl _
  | left _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)
  | right _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

structure World where
  asks : Nat → Ty → Prop
  lower : ∀ {i t}, asks i t → tier t < level i
  unmarked : ∀ {i t}, asks i t → level i < 3
  job : Nat → Nat → Ty
  bounded : ∀ n i, tier (job n i) < 3

/-- A projection may finish with one profile lookup, yielding an arrow. -/
inductive Pick (W : World) (t : Ty) : Ty → Prop where
  | part : Part t u → Pick W t u
  | read : Part t (.atom i) → W.asks i u → Part u (.arr a b) → Pick W t (.arr a b)

theorem Pick.pre (p : Pick W t u) (h : Part s t) : Pick W s u := by
  cases p with
  | part q => exact .part (h.trans q)
  | read q k l => exact .read (h.trans q) k l

theorem Pick.arr (p : Pick W (.arr a b) u) : u = .arr a b := by
  cases p with
  | part q => exact q.arr
  | read q _ _ => cases q.arr

theorem Pick.down (p : Pick W t u) :
    tier u < tier t ∨ (tier u ≤ tier t ∧ ht 0 u ≤ ht 0 t) := by
  cases p with
  | part q => exact .inr ⟨part_tier q,q.le 0⟩
  | read q k l =>
    exact .inl (Nat.lt_of_le_of_lt (part_tier l) (Nat.lt_of_lt_of_le (W.lower k) (part_tier q)))

theorem Pick.marked (p : Pick W (.atom i) u) (h : level i = 3) : u = .atom i := by
  cases p with
  | part q => exact q.atom
  | read q k _ =>
    cases q.atom
    exact False.elim ((Nat.ne_of_lt (W.unmarked k)) h)

def Sight (W : World) (z : Col) (r : Row) (a b : Ty) :=
  z r = .arr a b ∨ ∃ n i, i % 8 < 4 ∧ Match z r n i ∧ Pick W (W.job n i) (.arr a b)

def View (W : World) (f a b : Col) :=
  ∃ z : Col, (∀ r, Pick W (f r) (z r)) ∧ ∀ r, Sight W z r (a r) (b r)

theorem Sight.down (h : Sight W z r a b) (p : Pick W t (z r)) :
    tier (.arr a b) < tier t ∨
    (tier (.arr a b) ≤ tier t ∧ ht 0 (.arr a b) ≤ ht 0 t) := by
  rcases h with e | ⟨n,i,k,s,u⟩
  · rw [e] at p; exact p.down
  · have d := u.down
    have l := W.bounded n i
    have j := p.down
    rw [s r .refl,mark_tier k] at j
    omega

end FrontierResearch.Cube.Fan
