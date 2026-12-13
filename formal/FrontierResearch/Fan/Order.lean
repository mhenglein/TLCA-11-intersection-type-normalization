import FrontierResearch.Fan.Shift

namespace FrontierResearch.Cube.Fan

/-- Contextual semantic inclusion, used on arbitrary regions. -/
def Leq (L : World) (a b : Ty) := ∀ U, Shift L U (const a) (const b)

theorem Leq.refl : Leq L a a := fun _ => .refl
theorem Leq.trans (h : Leq L a b) (k : Leq L b c) : Leq L a c :=
  fun u => (h u).trans (k u)
theorem Leq.proj (e : Part x y) : Leq L x y := fun _ => .project (fun _ _ => e)

theorem Leq.both (h : Leq L x a) (k : Leq L x b) : Leq L x (.meet a b) := by
  intro U f g m hf hg off t
  apply split_meet (X := const a) (Y := const b) (U := U) (by exact hg)
  intro V
  let r := mix (inter U V) (const a) f
  have first : Holds L r m :=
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

theorem Leq.meet (h : Leq L a c) (k : Leq L b d) :
    Leq L (.meet a b) (.meet c d) :=
  Leq.both ((Leq.proj (.left .same)).trans h) ((Leq.proj (.right .same)).trans k)

theorem Leq.arr (h : Leq L a' a) (k : Leq L b b') :
    Leq L (.arr a b) (.arr a' b') := fun u => (h u).arrow (k u)

theorem Leq.dist (L : World) (a b c : Ty) :
    Leq L (.meet (.arr a b) (.arr a c)) (.arr a (.meet b c)) := by
  intro U f g m hf hg e t
  refine holds_iff.mpr ⟨(denote _ _).strong t,?_⟩
  rintro x y ⟨z,h,k⟩
  have eq (r) (p : U r) : z r = .arr a (.meet b c) := by
    have q := h r; rw [hg r p] at q; exact q.arr
  have hx (r) (p : U r) := (k r).arrow (eq r p)
  refine ⟨(denote _ _).strong t,fun ρ u hu => ?_⟩
  apply split_meet (X := const b) (Y := const c) (U := U) (f := y)
    (fun r p => (hx r p).2.symm)
  intro V
  let Y := mix U (mix V (const b) (const c)) y
  have test : View L f x Y := by
    refine ⟨mix U (Cube.arr x Y) z,?_,?_⟩
    · intro r
      by_cases p : U r
      · rw [hf r p,inside _ _ _ p]
        apply Pick.part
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
        intro _ _ _ d s i v
        have q := d s i; rw [eq s v] at q; cases q
  exact ((holds_iff.mp t).2 _ _ test).2 ρ u hu


theorem Leq.left : Leq L (.meet a b) a := .proj (.left .same)
theorem Leq.right : Leq L (.meet a b) b := .proj (.right .same)
theorem Leq.combine (h : Leq L x (.arr a b)) (k : Leq L x (.arr a c)) :
    Leq L x (.arr a (.meet b c)) :=
  (h.both k).trans (.dist L _ _ _)

end FrontierResearch.Cube.Fan
