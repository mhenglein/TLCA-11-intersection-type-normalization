import FrontierResearch.Bracket.Language
import FrontierResearch.Cube.Identity

namespace FrontierResearch.Bracket
open Cube

def run (m : Term) := Term.app (rename Nat.succ m) (.var 0)

def halfBody (f : Term) := Term.lam
  (.app (.app (rename Nat.succ (rename Nat.succ f)) (.var 0)) (.app (.var 1) (.var 0)))

def half (f : Term) := Term.lam (halfBody f)

theorem first (f) : Step (.app sTerm f) (half f) := .beta _ _

theorem second_eq (f u) : inst (halfBody f) u = .lam (.app (run f) (run u)) := by
  simp only [inst,halfBody,subst,run,lift,one,subst_rename]
  exact congrArg Term.lam (congrArg (fun x =>
    Term.app (.app x (.var 0)) (run u)) (subst_vars f Nat.succ))

theorem second (f u) : Step (.app (half f) u) (.lam (.app (run f) (run u))) := by
  rw [← second_eq]
  exact .beta _ _

theorem s_path (f u) :
    Steps (.app (.app sTerm f) u) (.lam (.app (run f) (run u))) :=
  .cons (.left (first _)) (.cons (second _ _) (.refl _))

theorem s_full (x y v : Term) :
    Steps (.app (.app (.app sTerm x) y) v) (.app (.app x v) (.app y v)) := by
  apply ((s_path x y).under_app (.refl v)).trans
  apply Steps.cons (.beta _ _)
  have h (a : Term) : inst (run a) v = .app a v := by
    simp only [inst,run,subst,subst_rename,one]
    exact congrArg (fun t => t.app v) (subst_var a)
  change Steps (.app (inst (run x) v) (inst (run y) v)) _
  rw [h,h]
  exact .refl _

theorem run_bind (e : Expr) : Steps (run e.bind.term) e.term := by
  induction e with
  | var i =>
    cases i with
    | zero =>
      have p : Steps (run I.term) (run ident) := by
        exact ((show Steps I.term ident from I_path).under_app (.refl _))
      exact p.trans (.cons (.beta _ _) (.refl _))
    | succ => exact .cons (.left (.beta _ _)) (.cons (.beta _ _) (.refl _))
  | S | K => exact .cons (.left (.beta _ _)) (.cons (.beta _ _) (.refl _))
  | app f u l r =>
    exact (s_full (rename Nat.succ f.bind.term) (rename Nat.succ u.bind.term) (.var 0)).trans
      (l.under_app r)

theorem bind_steps (e : Expr) : Steps e.bind.term (.lam e.term) := by
  cases e with
  | var i =>
    cases i with
    | zero => exact I_path
    | succ => exact .cons (.beta _ _) (.refl _)
  | S | K => exact .cons (.beta _ _) (.refl _)
  | app f u => exact (s_path _ _).trans ((run_bind f).under_app (run_bind u)).under_lam

theorem compile_steps (m : Term) : Steps (compile m).term m := by
  induction m with
  | var => exact .refl _
  | app _ _ l r => exact l.under_app r
  | lam b ih => exact (bind_steps (compile b)).trans ih.under_lam

end FrontierResearch.Bracket
