import FrontierResearch.Counter.Columns

namespace FrontierResearch.Counter
open Trace hiding n

theorem stop_row (op : g[i]? = some (halt ys)) :
    Checks g (.stop i) a ↔ a = 0 ∨ a = pc 0 ∨ ∃ x ∈ ys, unit x = a := by
  unfold halt at op
  constructor
  · intro h
    cases h with
    | stop e k => rw [op] at e; cases e; simpa [entries] using k
  · intro k
    exact .stop op (by simpa [entries] using k)

theorem grow_row (op : g[i]? = some (grow ys p r q)) :
    Checks g (.grow i c) a ↔
      (a = 0 ∧ Checks (.mark 0 :: g) c 0 ∧ Checks (.mark 2 :: g) c (unit (r+1))) ∨
      (a = pc p ∧ Checks (.mark 1 :: g) c (pc q)) ∨
      (∃ x ∈ ys, a = unit x ∧ Checks (.mark 0 :: g) c (unit x)) := by
  unfold grow at op
  constructor
  · intro h
    cases h with
    | grow e row sub =>
      rw [op] at e; cases e
      simp [entries] at row
      rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨x,h,rfl,rfl⟩
      · exact .inl ⟨rfl,sub _ (by simp [entries]; exact .inl rfl),sub _ (by simp [entries]; exact .inr rfl)⟩
      · exact .inr (.inl ⟨rfl,sub _ List.mem_cons_self⟩)
      · exact .inr (.inr ⟨x,h,rfl,sub _ List.mem_cons_self⟩)
  · rintro (⟨rfl,h,k⟩|⟨rfl,h⟩|⟨x,h,rfl,k⟩)
    · refine .grow op List.mem_cons_self ?_
      simpa [entries] using And.intro h k
    · exact .grow (ds := ((1,pc q),[])) op (by simp [entries]) (by simpa [entries] using h)
    · exact .grow (ds := ((0,unit x),[])) op (by simp [entries]; grind) (by simpa [entries] using k)

theorem drop_row (op : g[i]? = some (dropUnit ys p r q)) :
    Checks g (.move i j c) a ↔
      (a = 0 ∧ g[j]? = some (.mark 0) ∧ Checks g c 0) ∨
      (a = pc p ∧ g[j]? = some (.mark 1) ∧ Checks g c (pc q)) ∨
      (a = unit (r+1) ∧ g[j]? = some (.mark 2) ∧ Checks g c (unit 0)) ∨
      ∃ x ∈ ys, a = unit x ∧ g[j]? = some (.mark 0) ∧ Checks g c (unit x) := by
  unfold dropUnit at op
  constructor
  · intro h
    cases h with
    | move e m row sub =>
      rw [op] at e; cases e
      simp [entries] at row
      grind
  · rintro (⟨rfl,m,h⟩|⟨rfl,m,h⟩|⟨rfl,m,h⟩|⟨x,h,rfl,m,k⟩)
    · exact .move op m List.mem_cons_self h
    · exact .move op m (by simp [entries]) h
    · exact .move op m (by simp [entries]) h
    · exact .move op m (by simp [entries]; grind) k

theorem zero_row (op : g[i]? = some (testZero ys p r q)) :
    Checks g (.move i j c) a ↔ g[j]? = some (.mark 0) ∧
      ((a = 0 ∧ Checks g c 0) ∨
      (a = pc p ∧ Checks g c (pc q)) ∨
      ∃ x ∈ ys, x ≠ r+1 ∧ a = unit x ∧ Checks g c (unit x)) := by
  unfold testZero at op
  constructor
  · intro h
    cases h with
    | move e m row sub =>
      rw [op] at e; cases e
      simp [entries] at row
      grind
  · rintro ⟨m,⟨rfl,h⟩|⟨rfl,h⟩|⟨x,h,ne,rfl,k⟩⟩
    · exact .move op m List.mem_cons_self h
    · exact .move op m (by simp [entries]) h
    · exact .move op m (by simp [entries]; grind) k

end FrontierResearch.Counter
