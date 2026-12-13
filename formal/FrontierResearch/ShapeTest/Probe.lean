import FrontierResearch.Uniform.Tests
import FrontierResearch.ShapeTest.Equation

/-! A probe can realize any strongly normalizing term. It therefore passes
b → c when b means inert and c means strongly normalizing. -/
namespace FrontierResearch.ShapeTest
open Marker Uniform

/-- Even a neutral normal form may be assigned an arrow in some context. -/
theorem arrow_typing (h : Strong m) : ∃ g a z, Has [] g m (.arr a z) := by
  induction h with
  | intro m next ih =>
    have ready : Ordinary.Ready m := fun _ st => ordinary_complete (next _ st)
    cases Ordinary.shape m ready with
    | flexible all =>
      obtain ⟨g,t⟩ := all (.arr b b)
      exact ⟨g,b,b,t⟩
    | lam t =>
      obtain ⟨g,_,t⟩ := t
      obtain ⟨_,a,z,_,body⟩ := t.view.origin
      exact ⟨g,a,z,.lam body⟩
    | head step exp =>
      obtain ⟨g,a,z,t⟩ := ih _ step
      obtain ⟨k,back⟩ := exp
      exact ⟨merge k g,a,z,back (merge_l _ _ _) (t.change (merge_r _ _ _))⟩

theorem apply_inert (hf : Strong f) (hu : Inert u) : Strong (.app f u) := by
  obtain ⟨g,a,_,t⟩ := arrow_typing hf
  obtain ⟨k,v⟩ := hu a
  exact empty_safe (.app (t.change (merge_l [] g k)) (v.change (merge_r [] g k)))

theorem clean_arrow (h : Clean w f) : Arrow Quiet Clean w f :=
  fun _ _ r _ hu s hs => apply_inert (All.ren h r s hs) (hu s hs)

theorem quiet_stable : Stable Quiet where
  clean _ _ h s hs := (h s hs).strong
  quiet _ _ h := h
  ren _ _ _ _ e h := All.ren h e
  back _ _ _ step h s hs := (h s hs).expand (step.2 s hs)

theorem clean_stable : Stable Clean where
  clean _ _ h := h
  quiet _ _ h s hs := (h s hs).strong
  ren _ _ _ _ e h := All.ren h e
  back := by
    intro w m n step h s hs
    obtain ⟨g,_,t⟩ := ordinary_complete (h s hs)
    obtain ⟨k,back⟩ := step.2 s hs
    exact empty_safe (back (merge_l [] k g) (t.change (merge_r [] k g)))

/-- The extra test accepts any lambda, but a bare index must be quiet. -/
inductive Guard : Pred where
  | quiet : Quiet w m → Guard w m
  | lam : Guard w (.lam t)
  | back : Before w m n → Guard w n → Guard w m

theorem Guard.ren (h : Guard w m) (e : Map w v r) : Guard v (rename r m) := by
  induction h generalizing v r with
  | quiet q => exact .quiet (All.ren q e)
  | lam => exact .lam
  | back st _ ih => exact .back (st.ren e) (ih e)

/-- Both derivations observe the same deterministic head path. -/
theorem joint_quiet (h : Test a w m) (k : Guard w m) : Quiet w m := by
  induction h with
  | quiet q => exact q
  | mark _ =>
    cases k with
    | quiet q => exact q
    | back step _ => cases step.1
  | back step _ ih =>
    cases k with
    | quiet q => exact q
    | lam => cases step.1
    | back step' tail =>
      have eq := step.1.unique step'.1
      subst_vars
      exact quiet_stable.back step (ih tail)

end FrontierResearch.ShapeTest
