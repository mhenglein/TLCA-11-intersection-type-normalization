import FrontierResearch.Bracket.Language
import FrontierResearch.Counter.TypeCode

namespace FrontierResearch.Suffix
open Cube Counter Counter.Coding

variable {S : Type} {v : S → Regs} {j : S → Nat}

def incl (x y : Ty) := link (ty x) (ty (.meet x y))

theorem clause {x y : S → Ty} (a : Can v (fun s => ty (x s)))
    (b : Can v (fun s => ty (y s))) : Can v (fun s => incl (x s) (y s)) :=
  a.pair (a.meet b)

theorem write_node (hj : Can v j) : Can v (fun s => ty (node (j s))) :=
  (Can.lit 0).pair (((Can.lit 16).mul hj).add (.lit 15))

theorem write_mark (b : Bool) (hj : Can v j) : Can v (fun s => ty (mark (j s) b)) :=
  (Can.lit 0).pair ((((Can.lit 2).mul hj).add (.lit b.toNat)).add (.lit 1))

theorem write_s (b : Bool) (hj : Can v j) : Can v
    (fun s => ty (sCase (j s) (j s+1) (j s+2) (j s+3) b)) :=
  let x := write_mark b hj
  let y := write_mark b (hj.add (.lit 1))
  let z := write_mark b (hj.add (.lit 2))
  let w := write_mark b (hj.add (.lit 3))
  (x.arr (y.arr z)).arr ((w.arr y).arr ((x.meet w).arr z))

theorem write_k (b : Bool) (hj : Can v j) :
    Can v (fun s => ty (kCase (j s) (j s+1) b)) :=
  let x := write_mark b hj
  x.arr ((write_mark b (hj.add (.lit 1))).arr x)

theorem app_code {l r : S → Tree} (hj : Can v j) (h : Can v (fun s => (l s).count))
    (a : Can v (fun s => theory ((l s).code (j s+1))))
    (b : Can v (fun s => theory ((r s).code (j s+1+(l s).count)))) :
    Can v (fun s => theory ((Tree.app (l s) (r s)).code (j s))) := by
  have u := hj.add (.lit 1)
  have root := clause (y := fun s => .arr (node (j s+1+(l s).count)) (node (j s)))
    (write_node u) ((write_node (u.add h)).arr (write_node hj))
  exact root.pair (appended a b)

theorem fixed (t : Tree) (hj : Can v j) : Can v (fun s => theory (t.code (j s))) := by
  induction t generalizing j with
  | S =>
    have w := fun b => write_s b ((Can.lit 8).mul hj)
    exact (clause (x := fun s => sPrint (8*j s)) ((w false).meet (w true))
      (write_node hj)).pair (.lit 0)
  | K =>
    have w := fun b => write_k b ((Can.lit 8).mul hj)
    exact (clause (x := fun s => kPrint (8*j s)) ((w false).meet (w true))
      (write_node hj)).pair (.lit 0)
  | app l r a b =>
    exact app_code (l := fun _ => l) (r := fun _ => r) hj (.lit _)
      (a (hj.add (.lit 1))) (b ((hj.add (.lit 1)).add (.lit _)))

end FrontierResearch.Suffix
