import FrontierResearch.Fan.Alphabet

namespace FrontierResearch.Total
open Cube Cube.Fan

/-- Specialize both copies on fresh cylinders. In this instance two of
the three letters denote whole profiles rather than finite types. -/
theorem instance_at (v) (n : Nat) :
    Leq (model v) comp (.arr (.arr (digit n) (digit (n+1))) (.arr (test (n+1)) (test n))) := by
  let W := model v
  have ok := rich_model v
  have low (i) : tier (digit i) < 3 := by rw [digit_level]; decide
  apply specialize_pair
  intro d
  obtain ⟨k,h,ha,hb,hc,_⟩ := ok 0 _ _ (.atom 0) (.atom 0) (low n) (low (n+1))
    (by decide) (by decide) d
  refine ⟨k,h,fun q => ?_⟩
  unfold test
  rw [← ha,← hb,← hc]
  exact ((read_job W k 0 (by decide) q).arrow (give_job W k 1 (by decide) q)).arrow
    (((read_job W k 1 (by decide) q).arrow (give_job W k 2 (by decide) q)).arrow
      ((give_job W k 0 (by decide) q).arrow (read_job W k 2 (by decide) q)))

def All (t : Tree) := ∀ n, Strong (.app t.term (numeral n))

theorem All.numeral_sn (a : All t) (n : Nat) : Strong (numeral n) :=
  Marker.sn_arg (a n)

theorem All.zero_sn (a : All t) : Strong z.term := a.numeral_sn 0

theorem All.succ_sn (a : All t) : Strong u.term := Marker.sn_fun (a.numeral_sn 1)

theorem All.source_sn (a : All t) : Strong t.term := Marker.sn_fun (a 0)

theorem All.start (a : All t) (source : Profile (model v) (node im) t.term) :
    Leq (model v) (node im) (node 0) := by
  apply to_root []
  intro n
  obtain ⟨_,_,typed⟩ := ordinary_complete (a n)
  exact (source.call (at_digit v n) typed).trans (.arr .refl .top)

theorem All.finish (a : All t) (seed : Profile (model v) (node 1) z.term) :
    Leq (model v) (node 0) (.arr (node 1) (.atom 0)) := by
  have h : Leq (model v) (node 1) (digit 0) :=
    (at_digit v 0).gather (a.numeral_sn 0) [] (fun x => seed.use x)
  exact (root_at _ 0).trans (.arr h .refl)

/-- X is closed under precomposition. For output n use the successor
profile at n and the input function's request at n+1. -/
theorem All.shift (a : All t) (next : Profile (model v) (node iu) u.term) :
    Leq (model v) comp (.arr (node iu) (.arr (node 0) (node 0))) := by
  apply to_root [node iu,node 0]
  intro n
  have s : Leq (model v) (node iu) (.arr (digit n) (digit (n+1))) :=
    next.apply (at_digit v n) (at_digit v (n+1)) (a.numeral_sn (n+1))
  exact (instance_at v n).trans (.arr s (.arr (root_at _ (n+1)) .refl))

end FrontierResearch.Total
