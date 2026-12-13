import FrontierResearch.Guarded.Theory

namespace FrontierResearch.Guarded

/-- For a lambda of type X the body must still return r.
The weaker result q is allowed only when viewing it at X → q. -/
def Body (g : Ctx) (m : Term) : Ty → Prop
  | .atom 0 => Has rules (push X g) m r
  | .atom (_+1) => True
  | .arr a b => Has rules (push a g) m b
  | .meet a b => Body g m a ∧ Body g m b

private theorem changeArrow (e : Equal rules a a') (d : Equal rules b b')
    (h : Has rules (push a g) m b) : Has rules (push a' g) m b' := by
  apply Has.conv _ d
  apply h.change
  intro i
  cases i with
  | zero => exact .conv (.var _ _) e.symm
  | succ i => exact .var _ _

theorem body_eq (e : Equal rules a b) : Body g m a ↔ Body g m b := by
  induction e with
  | given e =>
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false,incl,Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨fun h => ⟨h,h⟩,And.left⟩
    · exact ⟨fun h => ⟨h,useIncl (a := r) (b := q) (by simp [rules]) h⟩,And.left⟩
    · exact ⟨fun h => ⟨h,trivial⟩,And.left⟩
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k
  | arr e d _ _ => exact ⟨changeArrow e d,changeArrow e.symm d.symm⟩
  | meet _ _ h k => exact and_congr h k

theorem inversion (h : Has rules g (.lam m) t) : Body g m t := by
  have z : Close rules (fun u => ∃ a b, u = .arr a b ∧ Has rules (push a g) m b) t := h.view
  clear h
  induction z with
  | seed p => obtain ⟨_,_,rfl,k⟩ := p; exact k
  | pair _ _ h k => exact ⟨h,k⟩
  | left _ h => exact h.1
  | right _ h => exact h.2
  | conv _ e h => exact (body_eq e).mp h

theorem replace (h : Has E g m a) (e : Realizes E v s g) : Has E v (subst s m) a := by
  induction h generalizing v s with
  | var _ i => exact e i
  | lam _ ih => exact .lam (ih (e.lifted _))
  | app _ _ ih ik => exact .app (ih e) (ik e)
  | pair _ _ ih ik => exact .pair (ih e) (ik e)
  | left _ ih => exact .left (ih e)
  | right _ ih => exact .right (ih e)
  | conv _ p ih => exact .conv (ih e) p

theorem preserve (h : Has rules g m a) (st : Step m n) : Has rules g n a := by
  induction h generalizing n with
  | var => cases st
  | lam _ ih => cases st with | lam k => exact .lam (ih k)
  | @app g f a b u hf hu ih ik =>
    cases st with
    | beta body =>
      have hb : Has rules (push a g) body b := inversion hf
      apply replace hb (s := one u)
      intro i
      cases i with
      | zero => exact hu
      | succ i => exact .var _ _
    | left k => exact .app (ih k) hu
    | right k => exact .app hf (ik k)
  | pair _ _ ih ik => exact .pair (ih st) (ik st)
  | left _ ih => exact .left (ih st)
  | right _ ih => exact .right (ih st)
  | conv _ e ih => exact .conv (ih st) e

theorem preserve_all (h : Has rules g m a) (path : Steps m n) : Has rules g n a := by
  induction path with
  | refl => exact h
  | cons s _ ih => exact ih (preserve h s)

end FrontierResearch.Guarded
