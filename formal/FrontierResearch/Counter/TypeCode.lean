import FrontierResearch.Counter.ProgramCode

namespace FrontierResearch.Counter.Coding
open Trace hiding n

def ty : Ty → Nat
  | .atom i => link 0 i
  | .arr a b => link 1 (link (ty a) (ty b))
  | .meet a b => link 2 (link (ty a) (ty b))

def theory := seq (fun p : Ty × Ty => link (ty p.1) (ty p.2))

theorem link_eq {a b c d} : link a b = link c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg first h, by simpa using congrArg rest h⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem seq_inj {α : Type} {f : α → Nat} (h : ∀ a b, f a = f b → a = b)
    (l k : List α) (e : seq f l = seq f k) : l = k := by
  induction l generalizing k with
  | nil => cases k with
    | nil => rfl
    | cons => exact False.elim (Nat.succ_ne_zero _ e.symm)
  | cons a l ih => cases k with
    | nil => exact False.elim (Nat.succ_ne_zero _ e)
    | cons b k =>
      obtain ⟨p,q⟩ := link_eq.mp e
      rw [h a b p,ih k q]

theorem program_inj (P Q : Program) : program P = program Q → P = Q := by
  refine seq_inj ?_ P Q
  rintro ⟨p,o,r,q⟩ ⟨i,a,j,k⟩
  cases o <;> cases a <;> simp [edge,link_eq,tag]

theorem ty_inj (a b : Ty) (e : ty a = ty b) : a = b := by
  induction a generalizing b with
  | atom => cases b <;> simp_all [ty,link_eq]
  | arr x y ih jh | meet x y ih jh =>
    cases b <;> simp [ty,link_eq] at e <;> rw [ih _ e.1,jh _ e.2]

theorem theory_inj (E F : Theory) : theory E = theory F → E = F := by
  refine seq_inj ?_ E F
  rintro ⟨a,b⟩ ⟨x,y⟩ h
  exact Prod.ext (ty_inj _ _ (link_eq.mp h).1) (ty_inj _ _ (link_eq.mp h).2)

/-- We only need the two types printed by a slot. -/
def printed (x : Slot) := link (ty (symbolic x)) (ty (actual x))

namespace Can

variable {S : Type} {v : S → Regs} {f g : S → Nat}

theorem arr (a : Can v f) (b : Can v g) : Can v (fun s => link 1 (link (f s) (g s))) :=
  (lit 1).pair (a.pair b)
theorem meet (a : Can v f) (b : Can v g) : Can v (fun s => link 2 (link (f s) (g s))) :=
  (lit 2).pair (a.pair b)
theorem lab (a : Can v f) : Can v (fun s => ty (label (f s))) :=
  (lit 0).pair (((lit 2).mul a).add (lit 2))
theorem ctl (a : Can v f) : Can v (fun s => ty (label (pc (f s)))) :=
  (((lit 2).mul a).add (lit 1)).lab
theorem cellLab (a : Can v f) : Can v (fun s => ty (label (unit (f s)))) :=
  (((lit 2).mul a).add (lit 2)).lab

end Can

/-- Print a tail of a nonempty intersection in exactly the order of combine. -/
theorem rows {S : Type} {v : S → Regs} {l : S → List Nat} {z : S → Ty}
    (r : Nat → Ty) (hl : Can v (fun s => ns (l s))) (hz : Can v (fun s => ty (z s)))
    (hr : ∀ {T : Type} {w : T → Regs} {x : T → Nat}, Can w x → Can w (fun t => ty (r (x t)))) :
    Can v (fun s => ty ((l s).foldr (fun x a => .meet (r x) a) (z s))) :=
  fold_right (c := id) (d := ty) (l := l) (z := z) (fun _ x a => .meet (r x) a) hl hz
    (fun _ x _ _ hx ha => (hr (x := x) hx).meet ha)

end FrontierResearch.Counter.Coding
