import FrontierResearch.Cube.Meaning

namespace FrontierResearch.Cube
open Classical

/-- Replace a column on an entire region in an arbitrary surrounding column. -/
def Change (L : Schedule) (U : Region) (X Y : Col) :=
  ∀ ⦃f g m⦄, On U f X → On U g Y → Off U f g → Sat L f m → Sat L g m

theorem Change.refl : Change L U X X := by
  intro f g m hf hg e t
  have eq : f = g := Field.ext fun r => by
    by_cases p : U r
    · exact (hf r p).trans (hg r p).symm
    · exact e r p
  rwa [← eq]

theorem Change.trans (l : Change L U X Y) (k : Change L U Y Z) : Change L U X Z := by
  intro f g m hf hg e t
  have hy : On U (mix U Y f) Y := fun _ p => inside _ _ _ p
  exact k hy hg (fun r p => (outside _ _ _ p).trans (e r p))
    (l hf hy (fun _ p => (outside _ _ _ p).symm) t)

theorem Change.join (j : Join U V W) (h : Change L V X Y) (k : Change L W X Y) :
    Change L U X Y := by
  intro f g m a b d t
  have e : On V (mix V Y f) Y := fun _ p => inside _ _ _ p
  have l := h (fun r p => a r ((j.1 r).mpr (.inl p))) e
    (fun _ p => (outside _ _ _ p).symm) t
  apply k (g := g) _ (fun r p => b r ((j.1 r).mpr (.inr p))) _ l
  · exact fun r p => (outside _ _ _ (fun q => j.2 r q p)).trans (a r ((j.1 r).mpr (.inr p)))
  · intro r p
    by_cases q : V r
    · exact (inside _ _ _ q).trans (b r ((j.1 r).mpr (.inl q))).symm
    · exact (outside _ _ _ q).trans (d r (fun s => (j.1 r |>.mp s).elim q p))

theorem Change.empty (h : ∀ r, ¬ U r) : Change L U X Y := by
  intro f g m _ _ e t
  rwa [← Field.ext (fun r => e r (h r))]

theorem via_parts (t : Sat L f m) (e : ∀ r, Part (f r) (g r)) : Sat L g m := by
  refine sat_iff.mpr ⟨(interp L f).strong t,?_⟩
  rintro a b ⟨z,h,k⟩
  exact (sat_iff.mp t).2 a b ⟨z,fun r => (e r).trans (h r),k⟩

theorem Change.project (h : ∀ r, U r → Part (X r) (Y r)) : Change L U X Y := by
  intro f g m hf hg e t
  apply via_parts t
  intro r
  by_cases p : U r
  · rw [hf r p,hg r p]; exact h r p
  · rw [e r p]; exact .same

/-- For a meet it suffices to handle all finite-prefix choices, even
those that cut through a cylinder where a marker is tested. -/
theorem choose_meet (u : On U f (meet X Y))
    (h : ∀ V : Region, Sat L (mix U (mix V X Y) f) m) : Sat L f m := by
  refine sat_iff.mpr ⟨(interp _ _).strong (h allRows),?_⟩
  rintro a b ⟨z,k,l⟩
  let V : Region := zip Part X z
  apply (sat_iff.mp (h V)).2 a b
  refine ⟨z,?_,l⟩
  intro r
  by_cases p : U r
  · rw [inside _ _ _ p]
    by_cases q : V r
    · rw [inside _ _ _ q]; exact q
    · rw [outside _ _ _ q]
      have s := k r
      rw [u r p] at s
      change Part (.meet (X r) (Y r)) (z r) at s
      generalize e : z r = t at s
      cases s with
      | same =>
        rcases l r with eq|⟨_,_,v,_⟩
        · rw [e] at eq; cases eq
        · have eq := v r .refl; rw [e] at eq; cases eq
      | left hl => exact (q (e.symm ▸ hl : Part (X r) (z r))).elim
      | right hr => exact hr
  · rw [outside _ _ _ p]; exact k r

theorem Ready.outside (h : Ready L z r a b) (p : ¬ U r)
    (no : ∀ n i, Match z r n i → ∀ s, Same n r s → ¬ U s) :
    Ready L (mix U y z) r a b := by
  rcases h with e|⟨n,i,w,h⟩
  · exact .inl ((Cube.outside _ _ _ p).trans e)
  · exact .inr ⟨n,i,fun s k => (Cube.outside _ _ _ (no n i w s k)).trans (w s k),h⟩

theorem Change.arrow (hd : Change L U A' A) (hc : Change L U B B') :
    Change L U (arr A B) (arr A' B') := by
  intro f g m hf hg e t
  refine sat_iff.mpr ⟨(interp _ _).strong t,?_⟩
  rintro a b ⟨z,k,l⟩
  have eq (r) (p : U r) : z r = .arr (A' r) (B' r) := by
    have q := k r; rw [hg r p] at q; exact q.arr
  have test : Expose L f (mix U A a) (mix U B b) := by
    refine ⟨mix U (arr A B) z,?_,?_⟩
    · intro r
      by_cases p : U r
      · rw [inside _ _ _ p,hf r p]; exact .same
      · rw [outside _ _ _ p,e r p]; exact k r
    · intro r
      by_cases p : U r
      · rw [inside U A a p,inside U B b p]
        exact Or.inl (inside _ _ _ p)
      · rw [outside U A a p,outside U B b p]
        apply (l r).outside p
        intro n i d s u v
        have q := d s u; rw [eq s v] at q; cases q
  have next := (sat_iff.mp t).2 _ _ test
  refine ⟨next.1,fun ρ x h => ?_⟩
  have ha : Sat L (mix U A a) x :=
    hd (fun r p => ((l r).arrow (eq r p)).1.symm) (fun _ p => inside _ _ _ p)
       (fun _ p => (outside _ _ _ p).symm) h
  exact hc (fun _ p => inside _ _ _ p) (fun r p => ((l r).arrow (eq r p)).2.symm)
    (fun _ p => outside _ _ _ p) (next.2 ρ x ha)

end FrontierResearch.Cube
