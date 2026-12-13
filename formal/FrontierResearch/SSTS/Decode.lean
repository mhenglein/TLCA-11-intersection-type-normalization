import FrontierResearch.SSTS.Word

namespace FrontierResearch.SSTS
open Trace

theorem read_move {i j : Nat} (h : Checks g (.move i j c) (sym a))
    (op : g[i]? = some (.move (motion R t))) (e : g[j]? = some (.mark r)) :
    (r = L ∧ a = t.1.1 ∧ Checks g c (sym t.2.1)) ∨
    (r = Rgt ∧ a = t.1.2 ∧ Checks g c (sym t.2.2)) ∨ (r = D ∧ Checks g c (sym a)) := by
  cases h with
  | move x y row sub =>
    rw [op] at x
    rw [e] at y
    cases x
    cases y
    rcases symbol_row row with ⟨rfl,rfl,ha⟩ | ⟨rfl,rfl,ha⟩ | ⟨rfl,rfl,_⟩
    · exact .inl ⟨rfl,ha,sub⟩
    · exact .inr (.inl ⟨rfl,ha,sub⟩)
    · exact .inr (.inr ⟨rfl,sub⟩)

theorem all_one (w : Word) (k : Nat) (len : w.length = k)
    (h : ∀ (i a : Nat), w[i]? = some a → a = 1) : w = List.replicate k 1 := by
  subst k
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,List.replicate_succ]
    rw [h 0 a rfl, ← ih (fun i b hb => h (i+1) b hb)]
theorem decode_run (h : Row R k c w) (len : w.length = k+1) :
    Steps R w (List.replicate (k+1) 1) := by
  induction c generalizing w with
  | stop i =>
    obtain ⟨hs,h⟩ := h
    cases hs with
    | stop op _ =>
      obtain ⟨mem,ops⟩ := run_op op (by simp)
      cases stop_op mem
      have eq := all_one w _ len (by
        intro j a ha
        cases h j a ha with
        | stop o row =>
          rw [ops] at o
          cases o
          simpa [finish,entries,sym,guardLabel] using row)
      rw [eq]
      exact .refl
  | grow i c ih =>
    cases h.1 with
    | grow op row _ =>
      rcases grow_op (run_op op (by simp)).1 with rfl | rfl <;>
        simp [entries,expand,start,guardLabel,Z,P,M] at row
  | move i j c ih =>
    obtain ⟨hs,h⟩ := h
    cases hs with
    | move op edgeOp row sub =>
      obtain ⟨mem,ops⟩ := run_op op (by simp)
      obtain ⟨t,ht,rfl⟩ := move_op mem
      obtain ⟨rfl,rfl⟩ := guard_role row
      rcases marker_cases edgeOp with idle | ⟨p,hp,col⟩
      · refine ih ⟨sub,?_⟩ len
        intro m a ha
        simpa [D,L,Rgt] using read_move (h m a ha) (ops m) (idle m)
      · obtain ⟨u,v,a,b,rfl,rfl⟩ := two_at w p (by omega)
        have left := read_move (h _ _ (pair_left u v a b)) (ops _) (col _)
        have right := read_move (h _ _ (pair_right u v a b)) (ops _) (col _)
        simp [color,L,Rgt,D] at left right
        obtain ⟨rfl,left⟩ := left
        obtain ⟨rfl,right⟩ := right
        refine .cons (.rewrite u v ht) (ih ⟨sub,?_⟩ (by simpa using len))
        intro m x hx
        by_cases hi : m = u.length
        · subst m
          rw [pair_left] at hx
          cases hx
          exact left
        by_cases hj : m = u.length+1
        · subst m
          rw [pair_right] at hx
          cases hx
          exact right
        rw [elsewhere u v _ _ t.1.1 t.1.2 hi hj] at hx
        simpa [color,hi,hj,L,Rgt,D] using read_move (h _ _ hx) (ops _) (col _)

end FrontierResearch.SSTS
