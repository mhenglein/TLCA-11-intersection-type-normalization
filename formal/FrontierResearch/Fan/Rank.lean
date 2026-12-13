import FrontierResearch.Fan.Profiles

namespace FrontierResearch.Cube.Fan

noncomputable def band (f : Col) := tier (f (Classical.choose (f.peak tier)))

theorem within (f : Col) (r : Row) : tier (f r) ≤ band f :=
  Classical.choose_spec (f.peak tier) r

def score (k : Nat) (a : Ty) := if tier a = k then ht 0 a + 1 else 0

noncomputable def peakRow (f : Col) := Classical.choose (f.peak (score (band f)))

noncomputable def depth (f : Col) := ht 0 (f (peakRow f))

theorem high (f : Col) : tier (f (peakRow f)) = band f := by
  let r := Classical.choose (f.peak tier)
  have h : score (band f) (f r) ≤ score (band f) (f (peakRow f)) :=
    Classical.choose_spec (f.peak (score (band f))) r
  unfold score at h
  rw [if_pos (show tier (f r) = band f from rfl)] at h
  split at h
  · assumption
  · omega

theorem within_depth (h : tier (f r) = band f) : ht 0 (f r) ≤ depth f := by
  have l : score (band f) (f r) ≤ score (band f) (f (peakRow f)) :=
    Classical.choose_spec (f.peak (score (band f))) r
  unfold score at l
  rw [if_pos h,if_pos (high f)] at l
  exact Nat.le_of_succ_le_succ l

def Smaller (a f : Col) := band a < band f ∨ (band a = band f ∧ depth a < depth f)

/-- Look only at rows of maximal tier when comparing finite heights.
Opening a profile may expose ordinary arrows of unbounded height. -/
theorem View.down (h : View W f a b) : Smaller a f ∧ Smaller b f := by
  obtain ⟨z,p,e⟩ := h
  have lower (x : Col) (pick : ∀ r, x r = a r ∨ x r = b r) : Smaller x f := by
    let r := peakRow x
    have s : tier (x r) = band x := high _
    have u : ht 0 (x r) = depth x := rfl
    have k := (e r).down (p r)
    have d := within f r
    have t : tier (x r) ≤ tier (.arr (a r) (b r)) := by
      rcases pick r with l|l <;> rw [l,tier] <;> omega
    have v : ht 0 (x r) < ht 0 (.arr (a r) (b r)) := by
      rcases pick r with l|l <;> rw [l,ht] <;> omega
    unfold Smaller
    by_cases l : tier (f r) = band f
    · have q := within_depth l
      omega
    · omega
  exact ⟨lower a (fun _ => .inl rfl),lower b (fun _ => .inr rfl)⟩

noncomputable def denote (W : World) (f : Col) : Candidate :=
  guarded (View W f) fun a b _ => arrow (denote W a) (denote W b)
termination_by (band f, depth f)
decreasing_by
  · have h := (View.down (by assumption : View W f _ _)).1
    rcases h with h|⟨h,k⟩
    · exact Prod.Lex.left _ _ h
    · rw [h]; exact Prod.Lex.right _ k
  · have h := (View.down (by assumption : View W f _ _)).2
    rcases h with h|⟨h,k⟩
    · exact Prod.Lex.left _ _ h
    · rw [h]; exact Prod.Lex.right _ k

abbrev Holds (W : World) (f : Col) := (denote W f).holds

theorem holds_iff : Holds W f m ↔ Strong m ∧ ∀ a b, View W f a b →
    (arrow (denote W a) (denote W b)).holds m := by
  unfold Holds
  rw [denote]
  rfl

theorem Sight.arrow (h : Sight W z r a b) (e : z r = .arr x y) : x = a ∧ y = b := by
  rcases h with eq|⟨_,_,_,p,_⟩
  · exact Ty.arr.inj (e.symm.trans eq)
  · have d := p r .refl; rw [e] at d; cases d

theorem holds_arr : Holds W (arr a b) m ↔ (arrow (denote W a) (denote W b)).holds m := by
  rw [holds_iff]
  have l : View W (arr a b) a b :=
    ⟨arr a b,fun _ => .part .same,fun _ => Or.inl rfl⟩
  refine ⟨fun h => h.2 _ _ l,fun h => ⟨h.1,?_⟩⟩
  rintro c d ⟨z,u,v⟩
  have e (r : Row) : a r = c r ∧ b r = d r := (v r).arrow (u r).arr
  rwa [← Field.ext (fun r => (e r).1),← Field.ext (fun r => (e r).2)]

end FrontierResearch.Cube.Fan
