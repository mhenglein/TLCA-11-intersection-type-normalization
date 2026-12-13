import FrontierResearch.Fan.Rank

namespace FrontierResearch.Cube.Fan
open Classical

/-- Replace a column on an entire region in an arbitrary surrounding column. -/
def Shift (L : World) (U : Region) (X Y : Col) :=
  ∀ ⦃f g m⦄, On U f X → On U g Y → Off U f g → Holds L f m → Holds L g m

theorem Shift.refl : Shift L U X X := by
  intro f g m hf hg e t
  have eq : f = g := Field.ext fun r => by
    by_cases p : U r
    · exact (hf r p).trans (hg r p).symm
    · exact e r p
  rwa [← eq]

theorem Shift.trans (l : Shift L U X Y) (k : Shift L U Y Z) : Shift L U X Z := by
  intro f g m hf hg e t
  have hy : On U (mix U Y f) Y := fun _ p => inside _ _ _ p
  exact k hy hg (fun r p => (outside _ _ _ p).trans (e r p))
    (l hf hy (fun _ p => (outside _ _ _ p).symm) t)

theorem Shift.join (j : Join U V W) (h : Shift L V X Y) (k : Shift L W X Y) :
    Shift L U X Y := by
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

theorem Shift.empty (h : ∀ r, ¬ U r) : Shift L U X Y := by
  intro f g m _ _ e t
  rwa [← Field.ext (fun r => e r (h r))]

theorem via_pick (t : Holds L f m) (e : ∀ r, Part (f r) (g r)) : Holds L g m := by
  refine holds_iff.mpr ⟨(denote L f).strong t,?_⟩
  rintro a b ⟨z,h,k⟩
  exact (holds_iff.mp t).2 a b ⟨z,fun r => (h r).pre (e r),k⟩

theorem Shift.project (h : ∀ r, U r → Part (X r) (Y r)) : Shift L U X Y := by
  intro f g m hf hg e t
  apply via_pick t
  intro r
  by_cases p : U r
  · rw [hf r p,hg r p]; exact h r p
  · rw [e r p]; exact .same

/-- For a meet it suffices to handle all finite-prefix choices, even
those that cut through a cylinder where a marker is tested. -/
theorem split_meet (u : On U f (meet X Y))
    (h : ∀ V : Region, Holds L (mix U (mix V X Y) f) m) : Holds L f m := by
  refine holds_iff.mpr ⟨(denote _ _).strong (h allRows),?_⟩
  rintro a b ⟨z,k,l⟩
  let V : Region := zip (Pick L) X z
  apply (holds_iff.mp (h V)).2 a b
  refine ⟨z,?_,l⟩
  intro r
  by_cases p : U r
  · rw [inside _ _ _ p]
    by_cases q : V r
    · rw [inside _ _ _ q]; exact q
    · rw [outside _ _ _ q]
      have s := k r
      rw [u r p] at s
      change Pick L (.meet (X r) (Y r)) (z r) at s
      generalize e : z r = t at s
      cases s with
      | part q' =>
        cases q' with
        | same =>
          rcases l r with eq|⟨_,_,_,v,_⟩
          · rw [e] at eq; cases eq
          · have eq := v r .refl; rw [e] at eq; cases eq
        | left hl => exact (q (e.symm ▸ Pick.part hl : Pick L (X r) (z r))).elim
        | right hr => exact .part hr
      | read q' h' k' =>
        cases q' with
        | left hl => exact (q (e.symm ▸ Pick.read hl h' k' : Pick L (X r) (z r))).elim
        | right hr => exact .read hr h' k'
  · rw [outside _ _ _ p]; exact k r

theorem Sight.outside (h : Sight L z r a b) (p : ¬ U r)
    (no : ∀ n i, i % 8 < 4 → Match z r n i → ∀ s, Same n r s → ¬ U s) :
    Sight L (mix U y z) r a b := by
  rcases h with e|⟨n,i,a,w,h⟩
  · exact .inl ((Cube.outside _ _ _ p).trans e)
  · exact .inr ⟨n,i,a,fun s k => (Cube.outside _ _ _ (no n i a w s k)).trans (w s k),h⟩

theorem Shift.arrow (hd : Shift L U A' A) (hc : Shift L U B B') :
    Shift L U (arr A B) (arr A' B') := by
  intro f g m hf hg e t
  refine holds_iff.mpr ⟨(denote _ _).strong t,?_⟩
  rintro a b ⟨z,k,l⟩
  have eq (r) (p : U r) : z r = .arr (A' r) (B' r) := by
    have q := k r; rw [hg r p] at q; exact q.arr
  have test : View L f (mix U A a) (mix U B b) := by
    refine ⟨mix U (arr A B) z,?_,?_⟩
    · intro r
      by_cases p : U r
      · rw [inside _ _ _ p,hf r p]; exact .part .same
      · rw [outside _ _ _ p,e r p]; exact k r
    · intro r
      by_cases p : U r
      · rw [inside U A a p,inside U B b p]
        exact Or.inl (inside _ _ _ p)
      · rw [outside U A a p,outside U B b p]
        apply (l r).outside p
        intro n i _ d s u v
        have q := d s u; rw [eq s v] at q; cases q
  have next := (holds_iff.mp t).2 _ _ test
  refine ⟨next.1,fun ρ x h => ?_⟩
  have ha : Holds L (mix U A a) x :=
    hd (fun r p => ((l r).arrow (eq r p)).1.symm) (fun _ p => inside _ _ _ p)
       (fun _ p => (outside _ _ _ p).symm) h
  exact hc (fun _ p => inside _ _ _ p) (fun r p => ((l r).arrow (eq r p)).2.symm)
    (fun _ p => outside _ _ _ p) (next.2 ρ x ha)

end FrontierResearch.Cube.Fan
