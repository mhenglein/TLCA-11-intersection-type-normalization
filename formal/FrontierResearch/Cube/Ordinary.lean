import FrontierResearch.Cube.Jobs

namespace FrontierResearch.Cube

theorem empty_equal (h : Equal [] a b) : a = b := by
  induction h with
  | given p => cases p
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ p q => exact p.trans q
  | arr _ _ p q | meet _ _ p q => rw [p,q]

def prefixTy (xs : List Ty) (t : Ty) := xs.foldr Ty.arr (paint t)

theorem prefix_mono (xs : List Ty) (h : paint a ⪯ paint b) : prefixTy xs a ⪯ prefixTy xs b := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact .arr .refl ih

theorem prefix_meet (xs : List Ty) :
    Ty.meet (prefixTy xs a) (prefixTy xs b) ⪯ prefixTy xs (.meet a b) := by
  induction xs with
  | nil => exact .refl
  | cons x xs ih => exact (Below.dist (a := x)).trans (.arr .refl ih)

/-- Distribute a meet over any fixed prefix of curried arguments. -/
theorem from_seeds {P : Ty → Prop} (xs : List Ty) (h : Close [] P t)
    (ok : ∀ t, P t → c ⪯ prefixTy xs t) : c ⪯ prefixTy xs t := by
  induction h with
  | seed p => exact ok _ p
  | pair _ _ l r => exact (l.both r).trans (prefix_meet xs)
  | left _ k => exact k.trans (prefix_mono xs .left)
  | right _ k => exact k.trans (prefix_mono xs .right)
  | conv _ e k => rwa [← empty_equal e]

theorem under (xs : List Ty) (h : Has [] g (.lam m) t)
    (k : ∀ a b, Has [] (push a g) m b → c ⪯ prefixTy xs (.arr a b)) :
    c ⪯ prefixTy xs t := by
  apply from_seeds xs (P := fun t => ∃ a b, t = .arr a b ∧ Has [] (push a g) m b) h.view
  rintro _ ⟨a,b,rfl,p⟩
  exact k a b p

theorem at_app (xs : List Ty) (h : Has [] g (.app f u) t)
    (k : ∀ a b, Has [] g f (.arr a b) → Has [] g u a → c ⪯ prefixTy xs b) :
    c ⪯ prefixTy xs t := by
  apply from_seeds xs (P := fun b => ∃ a, Has [] g f (.arr a b) ∧ Has [] g u a) h.view
  rintro _ ⟨a,p,q⟩
  exact k a _ p q

theorem at_var (h : Has [] g (.var i) t) : paint (g i) ⪯ paint t := by
  apply from_seeds [] (P := fun t => t = g i) h.view
  rintro _ rfl
  exact .refl

theorem variable_call (h : Has [] g (.app (.var i) (.var j)) t) :
    paint (g i) ⪯ Ty.arr (paint (g j)) (paint t) := by
  apply at_app [paint (g j)] h
  intro a b p q
  exact (at_var p).trans (.arr (at_var q) .refl)

def sTerm : Term := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))
def kTerm : Term := .lam (.lam (.var 1))
def sPrint (i : Nat) := copies (sCase i (i+1) (i+2) (i+3))
def kPrint (i : Nat) := copies (kCase i (i+1))

theorem s_request (i) (h : Has [] g sTerm t) : sPrint i ⪯ paint t := by
  apply under [] h
  intro f _ hf
  apply under [paint f] hf
  intro r _ hr
  apply under [paint f,paint r] hr
  intro x _ hx
  apply at_app [paint f,paint r,paint x] hx
  intro a b u v
  have p : paint f ⪯ Ty.arr (paint x) (.arr (paint a) (paint b)) := variable_call u
  have q : paint r ⪯ Ty.arr (paint x) (paint a) := variable_call v
  exact (s_many i x a b x).trans (.arr p (.arr q (.arr (.both .refl .refl) .refl)))

theorem k_request (i) (h : Has [] g kTerm t) : kPrint i ⪯ paint t := by
  apply under [] h
  intro x _ hx
  apply under [paint x] hx
  intro y _ hy
  exact (k_many i x y).trans (.arr .refl (.arr .refl (at_var hy)))

/-- Package all application premises at a node into one pair of
ordinary typings. The combination uses semantic distribution. -/
theorem both_inputs (h : Has [] g (.app f u) t) :
    ∃ a b, Has [] g f a ∧ Has [] g u b ∧ paint a ⪯ Ty.arr (paint b) (paint t) := by
  have z : Close [] (fun t => ∃ a, Has [] g f (.arr a t) ∧ Has [] g u a) t := h.view
  clear h
  induction z with
  | seed p =>
    obtain ⟨_,p,q⟩ := p
    exact ⟨_,_,p,q,.refl⟩
  | @pair a b _ _ l r =>
    obtain ⟨d,x,p,q,s⟩ := l
    obtain ⟨e,y,v,w,k⟩ := r
    have left : paint (.meet d e) ⪯ Ty.arr (paint (.meet x y)) (paint a) :=
      Below.left.trans (s.trans (.arr .left .refl))
    have right : paint (.meet d e) ⪯ Ty.arr (paint (.meet x y)) (paint b) :=
      Below.right.trans (k.trans (.arr .right .refl))
    exact ⟨_,_,.pair p v,.pair q w,left.combine right⟩
  | left _ ih =>
    obtain ⟨_,_,p,q,s⟩ := ih
    exact ⟨_,_,p,q,s.trans (.arr .refl .left)⟩
  | right _ ih =>
    obtain ⟨_,_,p,q,s⟩ := ih
    exact ⟨_,_,p,q,s.trans (.arr .refl .right)⟩
  | conv _ e ih => rwa [← empty_equal e]

end FrontierResearch.Cube
