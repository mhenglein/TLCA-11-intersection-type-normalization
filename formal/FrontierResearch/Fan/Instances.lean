import FrontierResearch.Fan.Schedule

namespace FrontierResearch.Cube.Fan

variable {W : World}
local infix:50 " ≺ " => Leq W

theorem prefix_le (xs : List Ty) (h : paint a ≺ paint b) : prefixTy xs a ≺ prefixTy xs b := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact .arr .refl ih

theorem prefix_pair (xs : List Ty) :
    Ty.meet (prefixTy xs a) (prefixTy xs b) ≺ prefixTy xs (.meet a b) := by
  induction xs with
  | nil => exact .refl
  | cons x xs ih => exact (Leq.dist W x _ _).trans (.arr .refl ih)

/-- Distribute a meet over any fixed prefix of curried arguments. -/
theorem via_seeds {P : Ty → Prop} (xs : List Ty) (h : Close [] P t)
    (ok : ∀ t, P t → c ≺ prefixTy xs t) : c ≺ prefixTy xs t := by
  induction h with
  | seed p => exact ok _ p
  | pair _ _ l r => exact (l.both r).trans (prefix_pair xs)
  | left _ k => exact k.trans (prefix_le xs .left)
  | right _ k => exact k.trans (prefix_le xs .right)
  | conv _ e k => rwa [← empty_equal e]

theorem below_lam (xs : List Ty) (h : Has [] g (.lam m) t)
    (k : ∀ a b, Has [] (push a g) m b → c ≺ prefixTy xs (.arr a b)) :
    c ≺ prefixTy xs t := by
  apply via_seeds xs (P := fun t => ∃ a b, t = .arr a b ∧ Has [] (push a g) m b) h.view
  rintro _ ⟨a,b,rfl,p⟩
  exact k a b p

theorem below_app (xs : List Ty) (h : Has [] g (.app f u) t)
    (k : ∀ a b, Has [] g f (.arr a b) → Has [] g u a → c ≺ prefixTy xs b) :
    c ≺ prefixTy xs t := by
  apply via_seeds xs (P := fun b => ∃ a, Has [] g f (.arr a b) ∧ Has [] g u a) h.view
  rintro _ ⟨a,p,q⟩
  exact k a _ p q

theorem below_var (h : Has [] g (.var i) t) : paint (g i) ≺ paint t := by
  apply via_seeds [] (P := fun t => t = g i) h.view
  rintro _ rfl
  exact .refl

theorem var_app (h : Has [] g (.app (.var i) (.var j)) t) :
    paint (g i) ≺ Ty.arr (paint (g j)) (paint t) := by
  apply below_app [paint (g j)] h
  intro a b p q
  exact (below_var p).trans (.arr (below_var q) .refl)

theorem req_s (ok : Rich W) (i) (h : Has [] g sTerm t) : sPrint (8*i) ≺ paint t := by
  apply below_lam [] h
  intro f _ hf
  apply below_lam [paint f] hf
  intro r _ hr
  apply below_lam [paint f,paint r] hr
  intro x _ hx
  apply below_app [paint f,paint r,paint x] hx
  intro a b u v
  have p : paint f ≺ Ty.arr (paint x) (.arr (paint a) (paint b)) := var_app u
  have q : paint r ≺ Ty.arr (paint x) (paint a) := var_app v
  exact (leaf_s ok i x a b x).trans (.arr p (.arr q (.arr (.both .refl .refl) .refl)))

theorem req_k (ok : Rich W) (i) (h : Has [] g kTerm t) : kPrint (8*i) ≺ paint t := by
  apply below_lam [] h
  intro x _ hx
  apply below_lam [paint x] hx
  intro y _ hy
  exact (leaf_k ok i x y).trans (.arr .refl (.arr .refl (below_var hy)))

end FrontierResearch.Cube.Fan
