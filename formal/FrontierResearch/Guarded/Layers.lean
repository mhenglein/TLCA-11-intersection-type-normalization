import FrontierResearch.Guarded.Head
import FrontierResearch.Guarded.Theory

/-! Two logical tests. The later arrow still satisfies the earlier test.
In the first, an X argument is unrestricted and the result r is observed.
In the second, q becomes observable too. -/
namespace FrontierResearch.Guarded
open Marker

def atomTest (i a : Nat) (m : Term) : Prop :=
  (a = 2 → Weak m) ∧ (0 < i → Weak m ∧ (a = 0 → ∀ u, Weak (.app m u)))

def test : Ty → Nat → Term → Prop
  | .atom a, i, m => atomTest i a m
  | .meet a b, i, m => test a i m ∧ test b i m
  | .arr a b, i, f => ∀ j, j ≤ i → ∀ u, test a j u → test b j (.app f u)

theorem earlier (h : test a i m) (l : j ≤ i) : test a j m := by
  induction a with
  | atom => exact ⟨h.1,fun p => h.2 (Nat.lt_of_lt_of_le p l)⟩
  | meet _ _ h₁ h₂ => exact ⟨h₁ h.1,h₂ h.2⟩
  | arr => exact fun _ d => h _ (Nat.le_trans d l)

theorem typed_spine (s : Spine m) (a : Ty) (i : Nat) : test a i m := by
  induction a generalizing m i with
  | atom => exact ⟨fun _ => ⟨0,.var s⟩,fun _ => ⟨⟨0,.var s⟩,fun _ _ => ⟨0,.var (.app s)⟩⟩⟩
  | meet _ _ l r => exact ⟨l s i,r s i⟩
  | arr _ _ _ h => exact fun j _ _ _ => h (.app s) j

theorem observed (h : test a 1 m) : Weak m := by
  induction a generalizing m with
  | atom => exact (h.2 (by decide)).1
  | meet _ _ l _ => exact l h.1
  | arr a _ _ ih => exact (ih (h 1 (by decide) _ (typed_spine (.var 0) a 1))).left

theorem undo (e : Head m n) (h : test a i n) : test a i m := by
  induction a generalizing i m n with
  | atom =>
    exact ⟨fun p => Weak.back e (h.1 p),fun p =>
      ⟨Weak.back e (h.2 p).1,fun z u => Weak.back (.left e) ((h.2 p).2 z u)⟩⟩
  | meet _ _ l k => exact ⟨l e h.1,k e h.2⟩
  | arr _ _ _ k => exact fun j l u a => k (.left e) (h j l u a)

theorem write (h : test (.arr X r) i m) : test X i m := by
  have all (u : Term) : Weak (.app m u) :=
    (h 0 (Nat.zero_le _) u ⟨by simp,by simp⟩).1 rfl
  exact ⟨by simp,fun _ => ⟨(all ident).left,fun _ => all⟩⟩

theorem readX (h : test X i m) : test (.arr X q) i m := by
  intro j le u _
  exact ⟨by simp,fun p => ⟨(h.2 (Nat.lt_of_lt_of_le p le)).2 rfl u,by simp⟩⟩

theorem forget (h : test r i m) : test q i m :=
  ⟨by simp,fun p => ⟨(h.2 p).1,by simp⟩⟩

theorem respects (e : Equal rules a b) : test a = test b := by
  induction e with
  | given e =>
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false,incl,Prod.mk.injEq] at e
    funext i m
    apply propext
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨fun h => ⟨h,write h⟩,And.left⟩
    · exact ⟨fun h => ⟨h,readX h⟩,And.left⟩
    · exact ⟨fun h => ⟨h,forget h⟩,And.left⟩
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k
  | arr _ _ h k | meet _ _ h k => funext i m; simp only [test,h,k]

theorem fundamental (h : Has rules g m a) (s : Nat → Term)
    (env : ∀ j, test (g j) i (s j)) : test a i (subst s m) := by
  induction h generalizing i s with
  | var _ j => exact env j
  | @lam a g b c _ ih =>
    intro j le u hu
    have inner := ih (i := j) (Trace.add u s) (by
      intro n
      cases n with
      | zero => exact hu
      | succ n => exact earlier (env n) le)
    have e : inst (subst (lift s) b) u = subst (Trace.add u s) b := by
      simp only [inst,subst_subst]
      congr 1
      funext n
      cases n with
      | zero => rfl
      | succ n => simp only [lift,subst_rename,one,Trace.add,subst_var]
    rw [← e] at inner
    exact undo (.beta _ _) inner
  | app _ _ l k => exact l s env i (Nat.le_refl _) _ (k s env)
  | pair _ _ l k => exact ⟨l s env,k s env⟩
  | left _ l => exact (l s env).1
  | right _ l => exact (l s env).2
  | conv _ e l => rw [← respects e]; exact l s env

theorem weak_head (h : Has rules g m a) : Weak m := by
  have ok := fundamental (i := 1) h Term.var (fun j => typed_spine (.var j) _ _)
  rw [subst_var] at ok
  exact observed ok

end FrontierResearch.Guarded
