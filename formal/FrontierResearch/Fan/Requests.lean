import FrontierResearch.Fan.Order

namespace FrontierResearch.Cube.Fan

/-- Profiles in the construction have only ordinary top-level components.
Under an arrow profiles of strictly lower tier are allowed. -/
def Bare (a : Ty) := ∀ i, Part a (.atom i) → level i = 0

theorem bare_paint (a : Ty) : Bare (paint a) := by
  intro i e
  have h := part_tier e
  rw [paint_tier] at h
  exact Nat.eq_zero_of_le_zero h

theorem bare_arrow : Bare (.arr a b) := by intro _ h; cases h.arr

theorem Leq.request (k : W.asks i t) (bare : Bare t) : Leq W (.atom i) t := by
  intro U f g m hf hg off h
  refine holds_iff.mpr ⟨(denote _ _).strong h,?_⟩
  rintro a b ⟨z,p,q⟩
  apply (holds_iff.mp h).2 a b
  refine ⟨z,?_,q⟩
  intro r
  by_cases u : U r
  · have v := p r
    rw [hg r u] at v
    change Pick W t (z r) at v
    rw [hf r u]
    generalize eq : z r = x at v ⊢
    cases v with
    | part v =>
      rw [← eq] at v ⊢
      rcases q r with e|⟨n,j,l,s,_⟩
      · rw [e] at v ⊢
        exact .read .same k v
      · rw [s r .refl] at v
        exact False.elim ((show (3 : Nat) ≠ 0 by decide)
          ((mark_tier l (r n)).symm.trans (bare _ v)))
    | read v k _ =>
      have r := W.lower k
      rw [bare _ v] at r
      exact False.elim (Nat.not_lt_zero _ r)
  · rw [off r u]; exact p r

/-- A literal arrow, possibly reached through a projection, is the only
way a low slot itself can help expose an arrow. -/
theorem asked_arrow (h : level i < 3) (p : Pick W (.atom i) (z r))
    (q : Sight W z r a b) : ∃ t, W.asks i t ∧ Part t (z r) := by
  generalize eq : z r = x at p ⊢
  cases p with
  | part s =>
    rw [← eq] at s ⊢
    have e := s.atom
    rcases q with w|⟨n,j,l,g,_⟩
    · rw [e] at w; cases w
    · have t := mark_tier l (r n)
      rw [← g r .refl,e] at t
      exact False.elim (Nat.ne_of_lt h t)
  | read s k v =>
    cases s.atom
    exact ⟨_,k,v⟩

theorem Leq.top : Leq W t (.atom 0) := by
  intro U f g m _ hg off h
  refine holds_iff.mpr ⟨(denote _ _).strong h,?_⟩
  rintro a b ⟨z,p,q⟩
  apply (holds_iff.mp h).2 a b
  refine ⟨z,?_,q⟩
  intro r
  by_cases u : U r
  · have v := p r
    rw [hg r u] at v
    obtain ⟨_,k,_⟩ := asked_arrow (i := 0) (by decide) v (q r)
    exact False.elim (Nat.not_lt_zero _ (W.lower k))
  · rw [off r u]; exact p r

abbrev chain (ds : List Ty) (t : Ty) := ds.foldr Ty.arr t

/-- Restore a profile under fixed arguments. All choices of the request
may depend on a finite prefix, including on the surrounding column. -/
theorem restore (ds : List Ty) (ex : ∃ t, W.asks i t)
    (whereAt : On U f (const (chain ds (.atom i))))
    (all : ∀ X : Col, (∀ r, U r → W.asks i (X r)) →
      Holds W (mix U (X.map (chain ds)) f) m) :
    Holds W f m := by
  obtain ⟨d,hd⟩ := ex
  induction ds generalizing f m with
  | nil =>
    refine holds_iff.mpr ⟨(denote _ _).strong (all (const d) (fun _ _ => hd)),?_⟩
    rintro a b ⟨z,p,q⟩
    obtain ⟨X,k⟩ := (zip Prod.mk U z).choose
      (fun v t => W.asks i t ∧ (v.1 → Part t v.2)) (by
        intro r
        by_cases u : U r
        · have v := p r
          rw [whereAt r u] at v
          obtain ⟨t,s,e⟩ := asked_arrow (W.unmarked hd) v (q r)
          exact ⟨t,s,fun _ => e⟩
        · exact ⟨d,hd,fun j => False.elim (u j)⟩)
    apply (holds_iff.mp (all X (fun r _ => (k r).1))).2 a b
    refine ⟨z,?_,q⟩
    intro r
    by_cases u : U r
    · rw [inside _ _ _ u]; exact .part ((k r).2 u)
    · rw [outside _ _ _ u]; exact p r
  | cons a ds ih =>
    have start := all (const d) (fun _ _ => hd)
    refine holds_iff.mpr ⟨(denote _ _).strong start,?_⟩
    rintro x y ⟨z,p,q⟩
    have eq (r) (u : U r) : z r = .arr a (chain ds (.atom i)) := by
      have v := p r; rw [whereAt r u] at v; exact v.arr
    have hx (r) (u : U r) := (q r).arrow (eq r u)
    refine ⟨(denote _ _).strong start,fun ρ arg ha => ?_⟩
    apply ih (fun r u => (hx r u).2.symm)
    intro X ok
    let Y := mix U (X.map (chain ds)) y
    apply ((holds_iff.mp (all X ok)).2 x Y ?_).2 ρ arg ha
    refine ⟨mix U (arr x Y) z,?_,?_⟩
    · intro r
      by_cases u : U r
      · rw [inside _ _ _ u,inside _ _ _ u]
        change Pick W (.arr a (chain ds (X r))) (.arr (x r) (Y r))
        rw [← (hx r u).1,show Y r = chain ds (X r) from inside _ _ _ u]
        exact .part .same
      · rw [outside _ _ _ u,outside _ _ _ u]; exact p r
    · intro r
      by_cases u : U r
      · exact .inl (inside _ _ _ u)
      · rw [show Y r = y r from outside _ _ _ u]
        apply (q r).outside u
        intro _ _ _ s j e v
        have k := s j e; rw [eq j v] at k; cases k


/-- Each actual view requires only finitely many pieces. Make the changes
one piece at a time before restoring the common target. -/
theorem Leq.collect (ds : List Ty) (ex : ∃ t, W.asks i t)
    (h : ∀ t, W.asks i t → Leq W x (chain ds t)) :
    Leq W x (chain ds (.atom i)) := by
  intro U f g m hf hg off v
  apply restore ds ex hg
  intro X t
  obtain ⟨n,hn⟩ := X.bounded
  have s : Shift W U (const x) (X.map (chain ds)) := by
    apply assemble (P := fun V => Shift W V (const x) (X.map (chain ds))) U n
      (fun _ _ _ => Shift.join)
    intro r
    by_cases a : ∃ q, inter U (cell n r) q
    · obtain ⟨q,u,b⟩ := a
      intro F G M first last outside good
      apply h _ (t _ u) _ first _ outside good
      intro j hj
      exact (last j hj).trans (congrArg (chain ds) (hn (Same.trans (Same.symm hj.2) b)))
    · exact .empty (fun q k => a ⟨q,k⟩)
  exact s hf (fun _ u => inside _ _ _ u) (fun r u => (off r u).trans
    (outside _ _ _ u).symm) v

end FrontierResearch.Cube.Fan
