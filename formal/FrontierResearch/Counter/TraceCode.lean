import FrontierResearch.Counter.ProgramCode

namespace FrontierResearch.Counter.Coding
open Trace hiding n

/-! Numeric codings used by the shared trace/table reduction. -/

/-- We only need the two types printed by a slot. -/
def printed (x : Slot) := link (ty (symbolic x)) (ty (actual x))

namespace Can

variable {S : Type} {v : S → Regs} {f g : S → Nat}

theorem lab (a : Can v f) : Can v (fun s => ty (label (f s))) :=
  (lit 0).pair (((lit 2).mul a).add (lit 2))
theorem ctl (a : Can v f) : Can v (fun s => ty (label (pc (f s)))) :=
  (((lit 2).mul a).add (lit 1)).lab
theorem cellLab (a : Can v f) : Can v (fun s => ty (label (unit (f s)))) :=
  (((lit 2).mul a).add (lit 2)).lab

end Can

/- Print a tail of a nonempty intersection in exactly the order of combine. -/
theorem rows {S : Type} {v : S → Regs} {l : S → List Nat} {z : S → Ty}
    (r : Nat → Ty) (hl : Can v (fun s => ns (l s))) (hz : Can v (fun s => ty (z s)))
    (hr : ∀ {T : Type} {w : T → Regs} {x : T → Nat}, Can w x → Can w (fun t => ty (r (x t)))) :
    Can v (fun s => ty ((l s).foldr (fun x a => .meet (r x) a) (z s))) :=
  fold_right (c := id) (d := ty) (l := l) (z := z) (fun _ x a => .meet (r x) a) hl hz
    (fun _ x _ _ hx ha => (hr (x := x) hx).meet ha)

end FrontierResearch.Counter.Coding
