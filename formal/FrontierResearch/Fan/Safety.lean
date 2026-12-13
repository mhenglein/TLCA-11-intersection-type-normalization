import FrontierResearch.Fan.Closure

namespace FrontierResearch.Total
open Cube Cube.Fan

/-- There is one assignment for three disjoint intervals and all shifts.
The three extra inclusions only need the profiles at the three roots. -/
theorem All.realized (a : All t) : ∃ W, Cube.Fan.Models (rules t) W := by
  obtain ⟨x,hx,for_z⟩ := assign_tree z 1 a.zero_sn
  obtain ⟨y,hy,for_u⟩ := assign_tree u iu a.succ_sn
  obtain ⟨s,hs,for_t⟩ := assign_tree t im a.source_sn
  let v := fun j => if j < iu then x j else if j < im then y j else s j
  have l : 1 < iu := Nat.lt_add_of_pos_right z.pos
  have r : iu < im := Nat.lt_add_of_pos_right u.pos
  have p (j) (e : 1 ≤ j) (f : j < iu) : Profile (model v) (node j) (x j) := by
    have w := at_node v (j := j) e
    rwa [show v j = x j by simp only [v,if_pos f]] at w
  have q (j) (e : iu ≤ j) (f : j < im) : Profile (model v) (node j) (y j) := by
    have w := at_node v (j := j) (by omega)
    rwa [show v j = y j by simp only [v,if_pos f,if_neg (Nat.not_lt_of_le e)]] at w
  have k (j) (e : im ≤ j) : Profile (model v) (node j) (s j) := by
    have w := at_node v (j := j) (by omega)
    rwa [show v j = s j by simp only [v,if_neg (Nat.not_lt_of_le e),if_neg (show ¬j < iu by omega)]] at w
  have zero := p 1 (Nat.le_refl _) l
  have step := q iu (Nat.le_refl _) r
  have start := k im (Nat.le_refl _)
  rw [hx] at zero
  rw [hy] at step
  rw [hs] at start
  have rich := rich_model v
  refine ⟨model v,Cube.Fan.Models.cons (a.start start) (Cube.Fan.Models.cons (a.shift step)
    (Cube.Fan.Models.cons (a.finish zero) ?_))⟩
  exact (for_z _ rich p).append
    ((for_u _ rich q).append (for_t _ rich (fun j e _ => k j e)))

/-- Arbitrary terms, contexts, result types, and full beta reduction. -/
theorem all_safe (t : Tree) (h : ∀ n, Strong (.app t.term (Bracket.translate (SNDiag.num n)).term)) :
    FiniteSafe (rules t) := by
  obtain ⟨_,model⟩ := All.realized (t := t) h
  exact model.safe

end FrontierResearch.Total
