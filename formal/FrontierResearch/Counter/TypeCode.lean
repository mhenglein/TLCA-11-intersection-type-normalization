import FrontierResearch.Counter.Folds
import OneRedex.Rules

namespace FrontierResearch.Counter.Coding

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

theorem ty_inj (a b : Ty) (e : ty a = ty b) : a = b := by
  induction a generalizing b with
  | atom => cases b <;> simp_all [ty,link_eq]
  | arr x y ih jh | meet x y ih jh =>
    cases b <;> simp [ty,link_eq] at e <;> rw [ih _ e.1,jh _ e.2]

theorem theory_inj (E F : Theory) : theory E = theory F → E = F := by
  refine seq_inj ?_ E F
  rintro ⟨a,b⟩ ⟨x,y⟩ h
  exact Prod.ext (ty_inj _ _ (link_eq.mp h).1) (ty_inj _ _ (link_eq.mp h).2)

namespace Can

variable {S : Type} {v : S → Regs} {f g : S → Nat}

theorem arr (a : Can v f) (b : Can v g) : Can v (fun s => link 1 (link (f s) (g s))) :=
  (lit 1).pair (a.pair b)
theorem meet (a : Can v f) (b : Can v g) : Can v (fun s => link 2 (link (f s) (g s))) :=
  (lit 2).pair (a.pair b)

end Can

end FrontierResearch.Counter.Coding
