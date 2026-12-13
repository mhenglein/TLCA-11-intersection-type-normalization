import FrontierResearch.Cube.Change

namespace FrontierResearch.Cube

/-- Contextual semantic inclusion, used on arbitrary regions. -/
def Refines (L : Schedule) (a b : Ty) := ∀ U, Change L U (const a) (const b)

theorem Refines.refl : Refines L a a := fun _ => .refl
theorem Refines.trans (h : Refines L a b) (k : Refines L b c) : Refines L a c :=
  fun u => (h u).trans (k u)
theorem Refines.proj (e : Part x y) : Refines L x y := fun _ => .project (fun _ _ => e)

theorem Refines.both (h : Refines L x a) (k : Refines L x b) : Refines L x (.meet a b) := by
  intro U f g m hf hg off t
  apply choose_meet (X := const a) (Y := const b) (U := U) (by exact hg)
  intro V
  let r := mix (inter U V) (const a) f
  have first : Sat L r m :=
    h (inter U V) (fun i p => hf i p.1)
      (fun _ p => inside _ _ _ p) (fun _ p => (outside _ _ _ p).symm) t
  apply k (diff U V) _ _ _ first
  · intro i p
    exact (outside _ _ _ (show ¬ inter U V i from fun z => p.2 z.2)).trans (hf i p.1)
  · intro i p
    rw [inside _ _ _ p.1,outside _ _ _ p.2]
  · intro i p
    by_cases l : U i
    · have q : V i := Classical.byContradiction fun e => p ⟨l,e⟩
      exact (inside (inter U V) _ _ ⟨l,q⟩).trans
        ((inside _ _ _ l).trans (inside _ _ _ q)).symm
    · exact (outside (inter U V) _ _ (fun z => l z.1)).trans
        ((off _ l).trans (outside _ _ _ l).symm)

theorem Refines.meet (h : Refines L a c) (k : Refines L b d) :
    Refines L (.meet a b) (.meet c d) :=
  Refines.both ((Refines.proj (.left .same)).trans h) ((Refines.proj (.right .same)).trans k)

theorem Refines.arr (h : Refines L a' a) (k : Refines L b b') :
    Refines L (.arr a b) (.arr a' b') := fun u => (h u).arrow (k u)

theorem Refines.dist (L : Schedule) (a b c : Ty) :
    Refines L (.meet (.arr a b) (.arr a c)) (.arr a (.meet b c)) := by
  intro U f g m hf hg e t
  refine sat_iff.mpr ⟨(interp _ _).strong t,?_⟩
  rintro x y ⟨z,h,k⟩
  have eq (r) (p : U r) : z r = .arr a (.meet b c) := by
    have q := h r; rw [hg r p] at q; exact q.arr
  have hx (r) (p : U r) := (k r).arrow (eq r p)
  refine ⟨(interp _ _).strong t,fun ρ u hu => ?_⟩
  apply choose_meet (X := const b) (Y := const c) (U := U) (f := y)
    (fun r p => (hx r p).2.symm)
  intro V
  let Y := mix U (mix V (const b) (const c)) y
  have test : Expose L f x Y := by
    refine ⟨mix U (Cube.arr x Y) z,?_,?_⟩
    · intro r
      by_cases p : U r
      · rw [hf r p,inside _ _ _ p]
        change Part (.meet (.arr a b) (.arr a c)) (.arr (x r) (Y r))
        rw [← (hx r p).1]
        unfold Y
        rw [inside _ _ _ p]
        by_cases q : V r
        · rw [inside _ _ _ q]; exact .left .same
        · rw [outside _ _ _ q]; exact .right .same
      · rw [outside _ _ _ p,e r p]; exact h r
    · intro r
      by_cases p : U r
      · exact Or.inl (inside _ _ _ p)
      · rw [show Y r = y r from outside _ _ _ p]
        apply (k r).outside p
        intro _ _ d s i v
        have q := d s i; rw [eq s v] at q; cases q
  exact ((sat_iff.mp t).2 _ _ test).2 ρ u hu

end FrontierResearch.Cube
