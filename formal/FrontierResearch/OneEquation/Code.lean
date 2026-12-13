import FrontierResearch.OneEquation.Pack
import FrontierResearch.Counter.TypeCode

namespace FrontierResearch.OneEquation
open Counter Counter.Coding

/-- Use the same selector domains in both rows, pair them and finish with the empty tail of a singleton list. -/
theorem packed {S : Type} {v : S → Regs} {l : S → Theory}
    (hl : Can v (fun s => theory (l s))) :
    Can v (fun s => theory [pack (l s)]) := by
  let c := fun p : Ty × Ty => link (ty p.1) (ty p.2)
  refine (fold_right (c := c) (d := c) (l := l) (z := fun _ => (.atom 0, .atom 0))
    (fun _ p q => combine p q) hl (Can.lit _) ?_).pair (Can.lit 0)
  intro T w π x y _ hx hy
  unfold c at hx hy
  have left := hx.left.arr (hy.left.arr hx.left)
  have right := hx.left.arr (hy.left.arr hy.left)
  exact ((left.arr hx.left).meet (right.arr hy.left)).pair
    ((left.arr hx.right).meet (right.arr hy.right))

theorem printer :
    ∃ f, Prim f ∧ ∀ E : Theory, f (input (theory E)) = theory [pack E] :=
  packed (v := fun E : Theory => input (theory E)) (l := id) ⟨_, .arg 0, fun _ => rfl⟩

end FrontierResearch.OneEquation
