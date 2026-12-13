import FrontierResearch.Tables
import FrontierResearch.Sound

/-! A column is constant once a finite prefix of its row has been fixed.
All branches of a proof talk about the same term. -/
namespace FrontierResearch.Cube

abbrev Row := Nat → Bool
def Same (n : Nat) (r s : Row) := ∀ i, i < n → r i = s i

theorem Same.refl : Same n r r := fun _ _ => rfl
theorem Same.symm (h : Same n r s) : Same n s r := fun i l => (h i l).symm
theorem Same.trans (h : Same n r s) (k : Same n s t) : Same n r t :=
  fun i l => (h i l).trans (k i l)
theorem Same.down (h : Same n r s) (l : k ≤ n) : Same k r s :=
  fun i e => h i (Nat.lt_of_lt_of_le e l)

def setBit (r : Row) (n : Nat) (b : Bool) : Row := fun i => if i = n then b else r i

theorem agree (r : Row) (n) (b) : Same n r (setBit r n b) :=
  fun _ e => (if_neg (Nat.ne_of_lt e)).symm

theorem at_bit (r : Row) (n) (b) : setBit r n b n = b := if_pos rfl

def Fixed (n : Nat) (f : Row → α) := ∀ ⦃r s⦄, Same n r s → f r = f s
theorem Fixed.mono (h : Fixed n f) (l : n ≤ m) : Fixed m f := fun _ _ k => h (k.down l)

structure Field (α : Type) where
  val : Row → α
  bounded : ∃ n, Fixed n val

instance : CoeFun (Field α) (fun _ => Row → α) := ⟨Field.val⟩

@[ext] theorem Field.ext {f g : Field α} (h : ∀ r, f r = g r) : f = g := by
  cases f; cases g
  congr 1
  exact funext h

def const (a : α) : Field α := ⟨fun _ => a,0,fun _ _ _ => rfl⟩

def Field.map (f : Field α) (g : α → β) : Field β :=
  ⟨fun r => g (f r),by
    obtain ⟨n,h⟩ := f.bounded
    exact ⟨n,fun _ _ e => congrArg g (h e)⟩⟩

def zip (g : α → β → γ) (f : Field α) (t : Field β) : Field γ :=
  ⟨fun r => g (f r) (t r),by
    obtain ⟨n,h⟩ := f.bounded
    obtain ⟨m,k⟩ := t.bounded
    exact ⟨max n m,fun _ _ e => congr (congrArg g
      (h (e.down (Nat.le_max_left _ _)))) (k (e.down (Nat.le_max_right _ _)))⟩⟩

abbrev Region := Field Prop
abbrev Col := Field Ty

def inter := zip And
def diff (U V : Region) := zip (fun a b => a ∧ ¬ b) U V
def allRows := const True
def cell (n : Nat) (r : Row) : Region := ⟨Same n r,n,fun _ _ e =>
  propext ⟨fun k => k.trans e,fun k => k.trans e.symm⟩⟩
def bit (n : Nat) : Field Bool := ⟨fun r => r n,n+1,fun _ _ e => e n (Nat.lt_succ_self n)⟩

noncomputable def mix (U : Region) (f g : Field α) : Field α := by
  classical
  exact zip (fun p v => if p then v.1 else v.2) U (zip Prod.mk f g)

theorem inside (U : Region) (f g : Field α) (h : U r) : mix U f g r = f r := if_pos h
theorem outside (U : Region) (f g : Field α) (h : ¬ U r) : mix U f g r = g r := if_neg h

def arr := zip Ty.arr
def meet := zip Ty.meet
def On (U : Region) (f g : Field α) := ∀ r, U r → f r = g r
def Off (U : Region) (f g : Field α) := ∀ r, ¬ U r → f r = g r
def Sub (U V : Region) := ∀ r, U r → V r

theorem cellSplit (n : Nat) (r : Row) (s : Row) :
    cell n r s ↔ cell (n+1) (setBit r n false) s ∨ cell (n+1) (setBit r n true) s := by
  constructor
  · intro h
    have e : Same (n+1) (setBit r n (s n)) s := by
      intro i l
      by_cases eq : i = n
      · subst i; exact at_bit _ _ _
      · exact (agree r n _ i (by omega)).symm.trans (h i (by omega))
    cases hs : s n <;> rw [hs] at e
    · exact Or.inl e
    · exact Or.inr e
  · rintro (h|h) <;> exact (agree _ _ _).trans (Same.down h (Nat.le_succ _))

def Join (U V W : Region) :=
  (∀ r, U r ↔ V r ∨ W r) ∧ ∀ r, V r → W r → False

theorem joinCell (n : Nat) (r : Row) :
    Join (cell n r) (cell (n+1) (setBit r n false)) (cell (n+1) (setBit r n true)) := by
  refine ⟨cellSplit n r,fun _ h k => ?_⟩
  have e := (Same.trans h (Same.symm k)) n (Nat.lt_succ_self n)
  simp only [at_bit] at e
  contradiction

/-- Inductively combine disjoint regions, allowing arbitrary fixed surrounding rows. -/
theorem assemble {P : Region → Prop} (U : Region) (n : Nat)
    (join : ∀ ⦃u v w⦄, Join u v w → P v → P w → P u)
    (piece : ∀ r, P (inter U (cell n r))) : P U := by
  suffices h : ∀ k m, m+k = n → ∀ r, P (inter U (cell m r)) by
    have eq : inter U (cell 0 (fun _ => false)) = U := by
      ext s
      exact ⟨And.left,fun k => ⟨k,fun i l => by omega⟩⟩
    simpa only [eq] using h n 0 (Nat.zero_add _) (fun _ => false)
  intro k m l r
  induction k generalizing m r with
  | zero => rw [show m = n by omega]; exact piece _
  | succ k ih =>
    have p := joinCell m r
    refine join ?_ (ih (m+1) (by omega) (setBit r m false))
      (ih (m+1) (by omega) (setBit r m true))
    exact ⟨fun s => (and_congr Iff.rfl (p.1 s)).trans and_or_left,
      fun s k t => p.2 s k.2 t.2⟩

end FrontierResearch.Cube
