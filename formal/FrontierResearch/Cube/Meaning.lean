import FrontierResearch.Cube.Tests

namespace FrontierResearch.Cube

def guarded (R : Col → Col → Prop)
    (test : ∀ a b, R a b → Candidate) : Candidate where
  holds m := Strong m ∧ ∀ a b (e : R a b), (test a b e).holds m
  strong := And.left
  reduce s h := ⟨h.1.inv s,fun a b e => (test a b e).reduce s (h.2 a b e)⟩
  expand_neutral k all :=
    ⟨.intro _ (fun n s => (all n s).1),fun a b e =>
      (test a b e).expand_neutral k (fun n s => (all n s).2 a b e)⟩
  renamed h r := ⟨base.renamed h.1 r,fun a b e => (test a b e).renamed (h.2 a b e) r⟩

noncomputable def interp (L : Schedule) (f : Col) : Candidate :=
  guarded (Expose L f) fun a b _ => arrow (interp L a) (interp L b)
termination_by rank L f
decreasing_by
  · exact Expose.down (by assumption) |>.1
  · exact Expose.down (by assumption) |>.2

abbrev Sat (L : Schedule) (f : Col) := (interp L f).holds

theorem sat_iff : Sat L f m ↔ Strong m ∧ ∀ a b, Expose L f a b →
    (arrow (interp L a) (interp L b)).holds m := by
  unfold Sat
  rw [interp]
  rfl

theorem literal : Expose L (arr a b) a b :=
  ⟨arr a b,fun _ => .same,fun _ => Or.inl rfl⟩

theorem Ready.arrow (h : Ready L z r a b) (e : z r = .arr x y) : x = a ∧ y = b := by
  rcases h with eq|⟨_,_,p,_⟩
  · exact Ty.arr.inj (e.symm.trans eq)
  · have d := p r .refl; rw [e] at d; cases d

theorem sat_arr : Sat L (arr a b) m ↔ (arrow (interp L a) (interp L b)).holds m := by
  rw [sat_iff]
  refine ⟨fun h => h.2 _ _ literal,fun h => ⟨h.1,?_⟩⟩
  rintro c d ⟨z,u,v⟩
  have e (r : Row) : a r = c r ∧ b r = d r := (v r).arrow (u r).arr
  rwa [← Field.ext (fun r => (e r).1),← Field.ext (fun r => (e r).2)]

end FrontierResearch.Cube
