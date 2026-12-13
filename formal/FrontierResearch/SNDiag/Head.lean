import FrontierResearch.Marker.World

namespace FrontierResearch.SNDiag
open Marker

/-- Each contraction can be reversed for strong normalization, including
when remaining arguments are present on the spine. -/
structure Hop (m n : Term) : Prop where
  step : Step m n
  undo : Ordinary.Expands m n

theorem Hop.left (h : Hop f g) (u : Term) : Hop (.app f u) (.app g u) :=
  ⟨.left h.step,h.undo.liftApp u⟩

theorem Hop.back (h : Hop m n) (sn : Strong n) : Strong m := by
  obtain ⟨g,_,t⟩ := ordinary_complete sn
  obtain ⟨k,e⟩ := h.undo
  exact empty_safe (e (merge_l [] k g) (t.change (merge_r [] k g)))

theorem call (s : Nat → Term) (b : Term) (k : Strong u) :
    Hop (.app (subst s (.lam b)) u) (subst (snoc u s) b) := by
  have eq : inst (subst (lift s) b) u = subst (snoc u s) b := by
    rw [inst,subst_subst]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [lift,subst_rename,one,snoc]
      exact subst_var _
  rw [← eq]
  exact ⟨.beta _ _,Ordinary.root _ (ordinary_complete k)⟩

inductive Path : Term → Term → Prop where
  | refl : Path m m
  | cons : Hop m n → Path n p → Path m p

theorem Path.trans (h : Path m n) (k : Path n p) : Path m p := by
  induction h with
  | refl => exact k
  | cons x _ ih => exact .cons x (ih k)

theorem Path.left (h : Path m n) (u : Term) : Path (.app m u) (.app n u) := by
  induction h with
  | refl => exact .refl
  | cons x _ ih => exact .cons (x.left _) ih

theorem Path.steps (h : Path m n) : Steps m n := by
  induction h with
  | refl => exact .refl _
  | cons x _ ih => exact .cons x.step ih

structure Stable (P : Term → Prop) : Prop where
  sn : ∀ ⦃m⦄, P m → Strong m
  back : ∀ ⦃m n⦄, Hop m n → P n → P m

theorem stableSN : Stable Strong := ⟨fun _ h => h,fun _ _ e => e.back⟩

theorem Stable.restore (ok : Stable P) (h : Path m n) (p : P n) : P m := by
  induction h with
  | refl => exact p
  | cons x _ ih => exact ok.back x (ih p)

theorem lam_strong (h : Strong b) : Strong (.lam b) := by
  obtain ⟨g,a,t⟩ := ordinary_complete h
  have h' : Has [] (push (g 0) (tailCtx g)) b a := by rw [push_tail]; exact t
  exact empty_safe (.lam h')

theorem id_sn : Strong ident := lam_strong (variable_inert 0).strong

end FrontierResearch.SNDiag
