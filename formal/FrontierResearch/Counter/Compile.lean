import FrontierResearch.Counter.SlotCode

namespace FrontierResearch.Counter.Coding
open Trace hiding n

variable {S : Type} {v : S → Regs} {P : S → Program} {n : S → Nat}

theorem printT (hp : Can v (fun s => program (P s))) (hn : Can v n) :
    Can v (fun s => ty (T (table (P s) (n s)))) := by
  let start := fun s => demand ((0,pc (n s)),[(0,0)])
  have hz : Can v (fun s => ty (start s)) :=
    (Can.lit (ty (.arr (role 0) (label 0)))).meet ((Can.lit (ty (role 0))).arr hn.ctl)
  refine fold_left (c := printed) (d := ty) (l := fun s => slots (P s)) (z := start)
    (fun _ t x => Ty.arr (symbolic x) t) (slotCode hp) hz ?_
  intro T w π a x _ ha hx
  unfold printed at hx
  exact hx.left.arr ha

theorem printU (hp : Can v (fun s => program (P s))) (n : S → Nat) :
    Can v (fun s => ty (U (table (P s) (n s)))) := by
  refine fold_left (c := printed) (d := ty) (l := fun s => slots (P s))
    (z := fun _ => .arr Y N) (fun _ t x => Ty.arr (actual x) t)
    (slotCode hp) (Can.lit (ty (.arr Y N))) ?_
  intro T w π a x _ ha hx
  unfold printed at hx
  exact hx.right.arr ha

theorem compile (hp : Can v (fun s => program (P s))) (hn : Can v n) :
    Can v (fun s => theory (reduce (P s) (n s))) := by
  have b := bootCode hp hn
  have t := printT b (numberEntry hn)
  have u := printU b (fun s => entry (n s))
  exact (t.pair (t.meet u)).pair (Can.lit 0)

/-- One total numeric function works on every valid program code. -/
theorem diagonal :
    ∃ f, Prim f ∧ ∀ P, f (input (program P)) = theory (reduce P (program P)) := by
  have h : Can (fun P => input (program P)) program := ⟨_,Prim.arg 0,fun _ => rfl⟩
  exact compile (P := id) h h

/-- The parameter is the input, while the program is fixed. -/
theorem fixed (P : Program) :
    ∃ f, Prim f ∧ ∀ n, f (input n) = theory (reduce P n) := by
  have h : Can input id := ⟨_,Prim.arg 0,fun _ => rfl⟩
  exact compile (P := fun _ => P) (Can.lit (program P)) h

end FrontierResearch.Counter.Coding
