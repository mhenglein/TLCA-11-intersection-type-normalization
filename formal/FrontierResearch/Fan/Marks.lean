import FrontierResearch.Fan.Requests

namespace FrontierResearch.Cube.Fan

def jobAt (L : World) (n i : Nat) := const (L.job n i)

theorem Sight.strict (h : Sight L z r a b) : ∀ x y, z r ≠ .meet x y := by
  intro x y e
  rcases h with f|⟨_,_,_,p,_⟩
  · rw [e] at f; cases f
  · have f := p r .refl; rw [e] at f; cases f

theorem read_job (L : World) (n i : Nat) (ok : i % 8 < 4) (q : Row) :
    Shift L (cell n q) (letter n i) (jobAt L n i) := by
  intro f g m hf hg d t
  refine holds_iff.mpr ⟨(denote _ _).strong t,?_⟩
  rintro a b ⟨z,k,l⟩
  have no (r) (p : cell n q r) (j c) (b : j % 8 < 4) : z r ≠ mark j c := by
    intro e
    have s := (k r).down
    rw [e,mark_tier b,hg r p] at s
    have l : tier (jobAt L n i r) < 3 := L.bounded _ _
    omega
  let y := mix (cell n q) (letter n i) z
  apply (holds_iff.mp t).2 a b
  refine ⟨y,?_,?_⟩
  · intro r
    by_cases p : cell n q r
    · rw [hf r p,show y r = letter n i r from inside _ _ _ p]; exact .part .same
    · rw [d r p,show y r = z r from outside _ _ _ p]; exact k r
  · intro r
    by_cases p : cell n q r
    · refine Or.inr ⟨n,i,ok,fun s e => inside _ _ _ (Same.trans p e),?_⟩
      have parts := k r; rw [hg r p] at parts
      rcases l r with eq|⟨_,_,b,w,_⟩
      · rw [eq] at parts; exact parts
      · exact (no r p _ _ b (w r .refl)).elim
    · exact (l r).outside p (fun _ _ b w s e u => no s u _ _ b (w s e))

/-- The converse direction accepts a choice from several marked letters
at the same bit. This is the direction needed at the argument of S. -/
theorem test_jobs {X Y : Col}
    (test : ∀ r t, Pick L (Y r) t → (∀ a b, t ≠ .meet a b) →
      ∃ i, t = mark i (r n) ∧ Part (X r) (L.job n i)) (q : Row) :
    Shift L (cell n q) X Y := by
  intro f g m hf hg d t
  refine holds_iff.mpr ⟨(denote _ _).strong t,?_⟩
  rintro a b ⟨z,k,l⟩
  have h (s) (p : Same n q s) := test s (z s)
    (by have v := k s; rw [hg s p] at v; exact v) (l s).strict
  have w : ∀ s, Same n q s → ∃ i, z s = mark i (s n) := by
    intro s e
    obtain ⟨i,eq,_⟩ := h s e
    exact ⟨i,eq⟩
  apply (holds_iff.mp t).2 a b
  refine ⟨mix (cell n q) (arr a b) z,?_,?_⟩
  · intro r
    by_cases p : cell n q r
    · rw [inside _ _ _ p,hf r p]
      obtain ⟨i,eq,pt⟩ := h r p
      rcases l r with e|⟨j,y,_,g,hg⟩
      · rw [eq] at e; cases e
      · have e := match_depth w g p .refl
        subst j
        have k := (mark_inj (eq.symm.trans (g _ .refl))).1
        subst y
        exact hg.pre pt
    · rw [outside _ _ _ p,d r p]; exact k r
  · intro r
    by_cases p : cell n q r
    · exact Or.inl (inside _ _ _ p)
    · apply (l r).outside p
      intro j i _ g s e u
      have eq := match_depth w g u e
      subst j
      exact p (Same.trans u e.symm)

theorem give_job (L : World) (n i : Nat) (ok : i % 8 < 4) (q : Row) :
    Shift L (cell n q) (jobAt L n i) (letter n i) :=
  test_jobs (fun r _ p _ => ⟨i,p.marked (mark_tier ok (r n)),.same⟩) q

theorem give_two (L : World) (n i j : Nat) (ok : i % 8 < 4) (ok' : j % 8 < 4) (q : Row) :
    Shift L (cell n q) (meet (jobAt L n i) (jobAt L n j))
      (meet (letter n i) (letter n j)) := by
  apply test_jobs
  intro r t p e
  change Pick L (.meet (mark i (r n)) (mark j (r n))) t at p
  cases p with
  | part p =>
    cases p with
    | same => exact (e _ _ rfl).elim
    | left k => exact ⟨i,k.atom,.left .same⟩
    | right k => exact ⟨j,k.atom,.right .same⟩
  | read p k s =>
    cases p with
    | left h => exact ⟨i,(Pick.read h k s).marked (mark_tier ok (r n)),.left .same⟩
    | right h => exact ⟨j,(Pick.read h k s).marked (mark_tier ok' (r n)),.right .same⟩

/-- Choose a fresh scheduled bit after the prefix defining the region. -/
theorem specialize_pair {f : Bool → Ty}
    (fresh : ∀ d, ∃ n, d ≤ n ∧ ∀ q, Shift L (cell n q) ((bit n).map f) (const t)) :
    Leq L (copies f) t := by
  intro U
  obtain ⟨d,h⟩ := U.bounded
  obtain ⟨n,e,k⟩ := fresh d
  have proj : Shift L U (const (copies f)) ((bit n).map f) := by
    apply Shift.project
    intro r _
    change Part (.meet (f false) (f true)) (f (r n))
    cases r n
    · exact .left .same
    · exact .right .same
  apply proj.trans
  apply assemble (P := fun W => Shift L W ((bit n).map f) (const t)) U n (fun _ _ _ => Shift.join)
  intro r
  by_cases p : U r
  · have eq : inter U (cell n r) = cell n r := by
      ext s
      exact ⟨And.right,fun q => ⟨(h (Same.down q e)) ▸ p,q⟩⟩
    rw [eq]; exact k r
  · exact .empty (fun _ q => p ((h (Same.down q.2 e)).symm ▸ q.1))

end FrontierResearch.Cube.Fan
