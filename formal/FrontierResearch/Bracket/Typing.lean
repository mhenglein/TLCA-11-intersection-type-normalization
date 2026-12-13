import FrontierResearch.Bracket.Reduction

namespace FrontierResearch.Bracket
open Cube

theorem move_app (h : Has E g (.app f u) t)
    (l : ∀ {b}, Has E g f b → Has E g f' b)
    (r : ∀ {b}, Has E g u b → Has E g u' b) :
    Has E g (.app f' u') t := by
  change table E (.app f' u') g t
  rw [table_app]
  have z : product E (table E f) (table E u) g t := h.view
  apply z.map
  rintro _ ⟨_,hf,hu⟩
  exact ⟨_,l hf,r hu⟩

theorem expand_s (body : Has E (push a g) (.app (run f) (run u)) t)
    (hf : Has E g f b) (hu : Has E g u c) :
    Has E g (.app (.app sTerm f) u) (.arr a t) := by
  have v : Has E g (.app (half f) u) (.arr a t) := by
    apply expand_head (b := halfBody f) _ hu
    rw [second_eq]
    exact .lam body
  exact v.app_change (fun _ h => expand_head h hf)

theorem apply_zero (h : Has E g f (.arr a b)) : Has E (push a g) (run f) b :=
  .app (h.weaken a) (.var (push a g) 0)

theorem constant (p : Has E (push a g) (rename Nat.succ m) b) :
    Has E g (.app kTerm m) (.arr a b) :=
  .app k_typing (p.pull _ rfl (fun _ => .var _ _))

theorem bind_type {e : Expr} (p : Has E (push a g) e.term b) :
    Has E g e.bind.term (.arr a b) := by
  induction e generalizing b with
  | var i =>
    cases i with
    | zero =>
      have f : Has E g kTerm (.arr a (.arr (.arr a a) b)) := .lam (.lam (p.weaken _))
      exact .app (.app simpleS f) k_typing
    | succ i => exact constant (m := .var i) p
  | K => exact constant (m := kTerm) p
  | S => exact constant (m := sTerm) p
  | app f u l r =>
    obtain ⟨_,_,hf,hu⟩ := p.inputs
    have body := move_app (f := f.term) (u := u.term) p
      (fun h => apply_zero (l h)) (fun h => apply_zero (r h))
    exact expand_s body (l hf) (r hu)

theorem compiled (t : Has E g m a) : Has E g (compile m).term a := by
  induction t with
  | var => exact .var _ _
  | lam _ ih => exact bind_type ih
  | app _ _ ih ik => exact .app ih ik
  | pair _ _ ih ik => exact .pair ih ik
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | conv _ e ih => exact .conv ih e

theorem preserves (h : Strong m) : Strong (compile m).term := by
  obtain ⟨_,_,p⟩ := ordinary_complete h
  exact empty_safe (compiled p)

theorem exact_sn (m : Term) : Strong (compile m).term ↔ Strong m :=
  ⟨strong_of_steps (compile_steps _),preserves⟩

theorem closed_iff (h : width m = 0) :
    Strong (translate m).term ↔ Strong m := by
  rw [closed h]
  exact exact_sn m

theorem preserves_application (x : width m = 0) (y : width u = 0) :
    Strong (.app (translate m).term (translate u).term) ↔ Strong (.app m u) := by
  rw [closed x,closed y]
  exact exact_sn (.app m u)

end FrontierResearch.Bracket
