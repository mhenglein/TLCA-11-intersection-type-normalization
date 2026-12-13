import FrontierResearch.Cube.Change

namespace FrontierResearch.Cube

def letter (n i : Nat) := (bit n).map (mark i)
def givenAt (L : Schedule) (n i : Nat) := const (L.value n i)

/-- Two tests overlapping on an entire prefix must use the same bit.
The role on one side may even vary between rows. -/
theorem match_depth (w : ∀ s, Same n q s → ∃ i, z s = mark i (s n))
    (h : Match z r j k) (p : Same n q t) (v : Same j r t) : j = n := by
  apply Classical.byContradiction
  intro ne
  let b := max j n
  let s := setBit t b (!t b)
  have l := (agree t b (!t b)).down (Nat.le_max_right j n)
  have u := (agree t b (!t b)).down (Nat.le_max_left j n)
  obtain ⟨_,eq⟩ := w _ p
  obtain ⟨_,eq'⟩ := w _ (p.trans l)
  have one := (mark_inj ((h _ v).symm.trans eq)).2
  have two := (mark_inj ((h _ (v.trans u)).symm.trans eq')).2
  change s j = s n at two
  have bad : s b = t b := by
    rcases Nat.lt_or_gt_of_ne ne with d|d
    · have e : b = n := Nat.max_eq_right (Nat.le_of_lt d)
      rw [e,← two,← one]
      exact (l j d).symm
    · have e : b = j := Nat.max_eq_left (Nat.le_of_lt d)
      rw [e,two,one]
      exact (u n d).symm
  unfold s at bad
  rw [at_bit] at bad
  cases h' : t b <;> simp [h'] at bad

theorem Ready.strict (h : Ready L z r a b) : ∀ x y, z r ≠ .meet x y := by
  intro x y e
  rcases h with f|⟨_,_,p,_⟩
  · rw [e] at f; cases f
  · have f := p r .refl; rw [e] at f; cases f

theorem realize_letter (L : Schedule) (n i : Nat) (q : Row) :
    Change L (cell n q) (letter n i) (givenAt L n i) := by
  intro f g m hf hg d t
  refine sat_iff.mpr ⟨(interp _ _).strong t,?_⟩
  rintro a b ⟨z,k,l⟩
  have no (r) (p : cell n q r) (j c) : z r ≠ mark j c := by
    intro e
    have s := (k r).le L.limit
    rw [e,ht_mark,hg r p] at s
    exact Nat.not_le_of_lt (L.small n i) s
  let y := mix (cell n q) (letter n i) z
  apply (sat_iff.mp t).2 a b
  refine ⟨y,?_,?_⟩
  · intro r
    by_cases p : cell n q r
    · rw [hf r p,show y r = letter n i r from inside _ _ _ p]; exact .same
    · rw [d r p,show y r = z r from outside _ _ _ p]; exact k r
  · intro r
    by_cases p : cell n q r
    · refine Or.inr ⟨n,i,fun s e => inside _ _ _ (Same.trans p e),?_⟩
      have parts := k r; rw [hg r p] at parts
      rcases l r with eq|⟨_,_,w,_⟩
      · rw [eq] at parts; exact parts
      · exact (no r p _ _ (w r .refl)).elim
    · exact (l r).outside p (fun _ _ w s e u => no s u _ _ (w s e))

/-- The converse direction accepts a choice from several marked letters
at the same bit. This is the direction needed at the argument of S. -/
theorem accept_marks {X Y : Col}
    (test : ∀ r t, Part (Y r) t → (∀ a b, t ≠ .meet a b) →
      ∃ i, t = mark i (r n) ∧ Part (X r) (L.value n i)) (q : Row) :
    Change L (cell n q) X Y := by
  intro f g m hf hg d t
  refine sat_iff.mpr ⟨(interp _ _).strong t,?_⟩
  rintro a b ⟨z,k,l⟩
  have h (s) (p : Same n q s) := test s (z s)
    (by have v := k s; rw [hg s p] at v; exact v) (l s).strict
  have w : ∀ s, Same n q s → ∃ i, z s = mark i (s n) := by
    intro s e
    obtain ⟨i,eq,_⟩ := h s e
    exact ⟨i,eq⟩
  apply (sat_iff.mp t).2 a b
  refine ⟨mix (cell n q) (arr a b) z,?_,?_⟩
  · intro r
    by_cases p : cell n q r
    · rw [inside _ _ _ p,hf r p]
      obtain ⟨i,eq,pt⟩ := h r p
      rcases l r with e|⟨j,y,g,hg⟩
      · rw [eq] at e; cases e
      · have e := match_depth w g p .refl
        subst j
        have k := (mark_inj (eq.symm.trans (g _ .refl))).1
        subst y
        exact pt.trans hg
    · rw [outside _ _ _ p,d r p]; exact k r
  · intro r
    by_cases p : cell n q r
    · exact Or.inl (inside _ _ _ p)
    · apply (l r).outside p
      intro j i g s e u
      have eq := match_depth w g u e
      subst j
      exact p (Same.trans u e.symm)

theorem accept_letter (L : Schedule) (n i : Nat) (q : Row) :
    Change L (cell n q) (givenAt L n i) (letter n i) :=
  accept_marks (fun _ _ p _ => ⟨i,p.atom,.same⟩) q

theorem accept_meet (L : Schedule) (n i j : Nat) (q : Row) :
    Change L (cell n q) (meet (givenAt L n i) (givenAt L n j))
      (meet (letter n i) (letter n j)) := by
  apply accept_marks
  intro r t p e
  change Part (.meet (mark i (r n)) (mark j (r n))) t at p
  cases p with
  | same => exact (e _ _ rfl).elim
  | left k => exact ⟨i,k.atom,.left .same⟩
  | right k => exact ⟨j,k.atom,.right .same⟩

end FrontierResearch.Cube
