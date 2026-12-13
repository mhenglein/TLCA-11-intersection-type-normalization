import FrontierResearch.Counter.TraceCode

namespace FrontierResearch.Counter.Coding
open Trace hiding n

variable {S : Type} {v : S → Regs} {p r q : S → Nat} {l : S → List Nat}

theorem growCode (hl : Can v (fun s => ns (l s))) (hp : Can v p)
    (hr : Can v r) (hq : Can v q) :
    Can v (fun s => printed (grow (l s) (p s) (r s) (q s))) := by
  let z := fun s => Ty.arr (.meet (.arr (role 2) (label (unit (r s + 1))))
    (.arr (role 0) (label 0))) (label 0)
  have hz : Can v (fun s => ty (z s)) :=
    (((Can.lit (ty (role 2))).arr (hr.add (Can.lit 1)).cellLab).meet
      (Can.lit (ty (.arr (role 0) (label 0))))).arr (Can.lit (ty (label 0)))
  have tail := rows (l := l) (z := z)
    (fun x => .arr (.arr (role 0) (label (unit x))) (label (unit x))) hl hz
    (fun h => ((Can.lit (ty (role 0))).arr h.cellLab).arr h.cellLab)
  simp only [printed,grow,symbolic,actual,combine,List.foldr_cons,List.foldr_map]
  exact ((((Can.lit (ty (role 1))).arr hq.ctl).arr hp.ctl).meet tail).pair (Can.lit (ty K))

theorem moveTail (hl : Can v (fun s => ns (l s))) :
    Can v (fun s => ty ((l s).foldr (fun x a => Ty.meet
      (.arr (role 0) (.arr (label (unit x)) (label (unit x)))) a)
      (.arr (role 0) (.arr (label 0) (label 0))))) :=
  rows (l := l) (z := fun _ => .arr (role 0) (.arr (label 0) (label 0)))
    (fun x => .arr (role 0) (.arr (label (unit x)) (label (unit x)))) hl
    (Can.lit (ty (.arr (role 0) (.arr (label 0) (label 0)))))
    (fun h => (Can.lit (ty (role 0))).arr (h.cellLab.arr h.cellLab))

theorem spendCode (hl : Can v (fun s => ns (l s))) (hp : Can v p)
    (hr : Can v r) (hq : Can v q) :
    Can v (fun s => printed (dropUnit (l s) (p s) (r s) (q s))) := by
  have spent := (Can.lit (ty (role 2))).arr
    ((Can.lit (ty (label (unit 0)))).arr (hr.add (Can.lit 1)).cellLab)
  simp only [printed,dropUnit,symbolic,actual,combine,List.foldr_cons,List.foldr_map]
  exact (((Can.lit (ty (role 1))).arr (hq.ctl.arr hp.ctl)).meet
    (spent.meet (moveTail hl))).pair (Can.lit (ty W))

theorem zeroCode (hl : Can v (fun s => ns (l s))) (hp : Can v p)
    (hr : Can v r) (hq : Can v q) :
    Can v (fun s => printed (testZero (l s) (p s) (r s) (q s))) := by
  have tail := moveTail (omitNum hl (hr.add (Can.lit 1)))
  simp only [printed,testZero,symbolic,actual,combine,List.foldr_cons,List.foldr_map]
  exact (((Can.lit (ty (role 0))).arr (hq.ctl.arr hp.ctl)).meet tail).pair (Can.lit (ty W))

theorem instCode {x : S → Edge} (hl : Can v (fun s => ns (l s)))
    (hx : Can v (fun s => edge (x s))) :
    Can v (fun s => printed (instruction (l s) (x s))) := by
  unfold edge at hx
  have op := hx.right.left
  have inc := growCode hl hx.left hx.right.right.left hx.right.right.right
  have dec := spendCode hl hx.left hx.right.right.left hx.right.right.right
  have zero := zeroCode hl hx.left hx.right.right.left hx.right.right.right
  refine (op.ifEq (Can.lit 0) inc (op.ifEq (Can.lit 1) dec zero)).ext ?_
  intro s
  rcases x s with ⟨p,o,r,q⟩
  cases o <;> rfl

theorem haltCode (hl : Can v (fun s => ns (l s))) :
    Can v (fun s => printed (halt (l s))) := by
  have tail := rows (l := l) (z := fun _ => label 0)
    (fun x => label (unit x)) hl (Can.lit (ty (label 0))) (fun h => h.cellLab)
  simp only [printed,halt,symbolic,actual,combine,List.foldr_cons,List.foldr_map]
  exact ((Can.lit (ty (label (pc 0)))).meet tail).pair (Can.lit (ty H))

theorem slotCode {P : S → Program} (hp : Can v (fun s => program (P s))) :
    Can v (fun s => seq printed (slots (P s))) := by
  have hl := alphabet hp
  have rest := mapped (l := P) (c := edge) (d := printed)
    (fun s => instruction (symbols (P s))) hp (fun _ _ e hx => instCode (e hl) hx)
  exact (Can.lit (printed (.mark 0))).pair ((Can.lit (printed (.mark 1))).pair
    ((Can.lit (printed (.mark 2))).pair ((haltCode hl).pair rest)))

end FrontierResearch.Counter.Coding
