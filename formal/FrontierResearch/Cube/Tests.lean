import FrontierResearch.Cube.Rows

/-! A test can read an arrow, or use an entire fresh binary split for a
scheduled letter. Each row first chooses one component, coherently. -/
namespace FrontierResearch.Cube

inductive Part : Ty → Ty → Prop where
  | same : Part t t
  | left : Part a t → Part (.meet a b) t
  | right : Part b t → Part (.meet a b) t

theorem Part.trans (h : Part a b) (k : Part b c) : Part a c := by
  induction h with
  | same => exact k
  | left _ ih => exact .left (ih k)
  | right _ ih => exact .right (ih k)

theorem Part.atom (h : Part (.atom i) t) : t = .atom i := by cases h; rfl
theorem Part.arr (h : Part (.arr a b) t) : t = .arr a b := by cases h; rfl

def ht (k : Nat) : Ty → Nat
  | .atom i => if i = 0 then 0 else k
  | .meet a b => max (ht k a) (ht k b)
  | .arr a b => max (ht k a) (ht k b) + 1

theorem Part.le (h : Part a b) (k : Nat) : ht k b ≤ ht k a := by
  induction h with
  | same => exact Nat.le_refl _
  | left _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)
  | right _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

def mark (k : Nat) (b : Bool) := Ty.atom (2*k + b.toNat + 1)

theorem mark_inj (e : mark k b = mark l c) : k = l ∧ b = c := by
  simp only [mark,Ty.atom.injEq] at e
  cases b <;> cases c <;> simp_all [Bool.toNat] <;> omega

theorem ht_mark (k i b) : ht k (mark i b) = k := by simp [ht,mark]

structure Schedule where
  limit : Nat
  value : Nat → Nat → Ty
  small : ∀ n i, ht limit (value n i) < limit

def Match (z : Col) (r : Row) (n i : Nat) :=
  ∀ s, Same n r s → z s = mark i (s n)

def Ready (L : Schedule) (z : Col) (r : Row) (a b : Ty) :=
  z r = .arr a b ∨ ∃ n i, Match z r n i ∧ Part (L.value n i) (.arr a b)

def Expose (L : Schedule) (f a b : Col) :=
  ∃ z : Col, (∀ r, Part (f r) (z r)) ∧ ∀ r, Ready L z r (a r) (b r)

theorem Ready.down (h : Ready L z r a b) : ht L.limit (.arr a b) ≤ ht L.limit (z r) := by
  rcases h with e | ⟨n,i,p,q⟩
  · rw [e]; exact Nat.le_refl _
  · rw [p r .refl,ht_mark]
    exact Nat.le_trans (q.le _) (Nat.le_of_lt (L.small _ _))

/-- A column takes its maximum at some row. -/
theorem Field.peak (f : Field α) (g : α → Nat) : ∃ r, ∀ s, g (f s) ≤ g (f r) := by
  obtain ⟨n,h⟩ := f.bounded
  let P := fun U : Region => ∃ r, ∀ s, U s → g (f s) ≤ g (f r)
  have ok : P allRows := by
    apply assemble (P := P) _ n
    · rintro u v w j ⟨a,ha⟩ ⟨b,hb⟩
      rcases Nat.le_total (g (f a)) (g (f b)) with p|p
      · refine ⟨b,fun r e => Or.elim ((j.1 r).mp e)
          (fun k => Nat.le_trans (ha _ k) p) (hb r)⟩
      · refine ⟨a,fun r e => Or.elim ((j.1 r).mp e)
          (ha r) (fun k => Nat.le_trans (hb _ k) p)⟩
    · exact fun r => ⟨r,fun _ k => Nat.le_of_eq (congrArg g (h k.2).symm)⟩
  obtain ⟨r,k⟩ := ok
  exact ⟨r,fun s => k s trivial⟩

noncomputable def topRow (L : Schedule) (f : Col) := Classical.choose (f.peak (ht L.limit))
noncomputable def rank (L : Schedule) (f : Col) := ht L.limit (f (topRow L f))

theorem at_rank (L : Schedule) (f : Col) (r : Row) : ht L.limit (f r) ≤ rank L f :=
  Classical.choose_spec (f.peak (ht L.limit)) r

theorem Expose.down (e : Expose L f a b) : rank L a < rank L f ∧ rank L b < rank L f := by
  obtain ⟨z,h,q⟩ := e
  have d (r : Row) := Nat.le_trans (q r).down (Nat.le_trans ((h r).le _) (at_rank L f r))
  constructor
  · have p := d (topRow L a)
    simp only [ht] at p
    exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) p
  · have p := d (topRow L b)
    simp only [ht] at p
    exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _) p

end FrontierResearch.Cube
