import FrontierResearch.Uniform.Tests
import FrontierResearch.Copy.Identity

/-! A limitation of the unrestricted marked-variable interpretation.
Only the first two input sorts in the S type require special tests. -/

namespace FrontierResearch.SProbe
open Marker Uniform

def shape (a b c e : Ty) :=
  Ty.arr (.arr a (.arr b c)) (.arr (.arr e b) (.arr (.meet a e) c))

def core : Term := .app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))
def S := Term.lam (.lam (.lam core))
def G (u : Term) := Term.lam (.lam (.lam
  (.app (.lam (rename Nat.succ core)) (.app (.app (.var 2) u) u))))

theorem S_typed : Has E g S (shape a b c e) := by
  let k := push (.meet a e) (push (.arr e b) (push (.arr a (.arr b c)) g))
  have f : Has E k (.var 2) (.arr a (.arr b c)) := .var _ _
  have h : Has E k (.var 1) (.arr e b) := .var _ _
  have x : Has E k (.var 0) (.meet a e) := .var _ _
  exact .lam (.lam (.lam (.app (.app f (.left x)) (.app h (.right x)))))

/-- Each new variable at this test can be realized by any SN term. -/
def Free (P : Pred) := ∀ w, ∃ a, P (fresh w a) (.var 0)

theorem free_test (a : Nat) : Free (Test a) := fun _ => ⟨a,.mark rfl⟩

theorem twice (a : Free P) (b : Free Q) (c : Stable R)
    (fok : Arrow P (Arrow Q R) w f) (x : Clean w u) (y : Clean w t) :
    Clean w (.app (.app f u) t) := by
  intro s hs
  obtain ⟨i,hi⟩ := a w
  obtain ⟨j,hj⟩ := b (fresh w i)
  have h := fok (Map.shifted _ _) hi (Map.shifted _ _) hj
  have hs' : Allows (snoc (subst s u) s) (fresh w i) :=
    hs.add (x := .slot (.mark i)) (u := subst s u) (x s hs)
  have r := c.clean h _
    (hs'.add (x := .slot (.mark j)) (u := subst s t) (y s hs))
  simp only [subst,realize_push] at r
  exact r

theorem abstraction (p : Stable P) (q : Stable Q) (s : Nat → Term)
    (inner : ∀ ⦃z r⦄, Map w z r → ∀ ⦃u⦄, P z u → Q z (subst (extend s r u) m)) :
    Arrow P Q w (subst s (.lam m)) := by
  intro z r hr u hu
  apply q.back (.root _ (p.clean hu))
  have e : inst (rename (upRen r) (subst (lift s) m)) u = subst (extend s r u) m := by
    simp only [inst,subst_rename,subst_subst]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [lift,subst_rename,upRen,one,extend]; exact subst_vars _ _
  rw [e]
  exact inner hr hu

theorem discard (p : Stable P) (s : Nat → Term) (h : P w (subst s m)) (cu : Clean w u) :
    P w (.app (.lam (subst (lift s) (rename Nat.succ m))) u) := by
  apply p.back (.root _ cu)
  have e : inst (subst (lift s) (rename Nat.succ m)) u = subst s m := by
    rw [inst,subst_rename,subst_subst]
    congr 1
    funext i
    simp only [lift,subst_rename]
    exact subst_var _
  rwa [e]


theorem meet_ok (p : Stable P) (q : Stable Q) : Stable (fun w m => P w m ∧ Q w m) where
  clean _ _ h := p.clean h.1
  quiet _ _ h := ⟨p.quiet h,q.quiet h⟩
  ren _ _ _ _ e h := ⟨p.ren e h.1,q.ren e h.2⟩
  back _ _ _ b h := ⟨p.back b h.1,q.back b h.2⟩

/-- The same three abstractions work with and without the discarded call. -/
theorem triple {v : Nat → Pred} (a : Stable (Sem v A)) (b : Stable (Sem v B))
    (c : Stable (Sem v C)) (e : Stable (Sem v D))
    (inner : ∀ w s, Arrow (Sem v A) (Arrow (Sem v B) (Sem v C)) w (s 2) →
      Sem v C w (subst s core) → Sem v C w (subst s m)) :
    Sem v (shape A B C D) w (.lam (.lam (.lam m))) := by
  rw [← subst_var (.lam (.lam (.lam m)))]
  apply abstraction (a.arr (b.arr c)) ((e.arr b).arr ((meet_ok a e).arr c))
  intro wf rf ef f hf
  apply abstraction (e.arr b) ((meet_ok a e).arr c)
  intro wg rg eg g hg
  apply abstraction (meet_ok a e) c
  intro wx rx ex x hx
  have f' := Arrow.ren (Arrow.ren hf eg) ex
  apply inner _ _ f'
  exact Arrow.apply (Arrow.apply f' hx.1) (Arrow.apply (Arrow.ren hg ex) hx.2)

theorem S_passes {v : Nat → Pred} (a : Stable (Sem v A)) (b : Stable (Sem v B))
    (c : Stable (Sem v C)) (e : Stable (Sem v D)) :
    Sem v (shape A B C D) w S :=
  triple a b c e (fun _ _ _ h => h)

theorem G_passes {v : Nat → Pred} (a : Stable (Sem v A)) (b : Stable (Sem v B))
    (c : Stable (Sem v C)) (e : Stable (Sem v D)) (ha : Free (Sem v A)) (hb : Free (Sem v B))
    (closed : ∀ s, subst s u = u) (sn : Strong u) :
    Sem v (shape A B C D) w (G u) := by
  apply triple a b c e
  intro z s hf h
  have clean : Clean z (subst s u) := by
    intro r _
    rwa [closed,closed]
  exact discard c s h (twice ha hb c hf clean clean)

/-- One witness passes every printed atomic S test, even without freshness. -/
theorem all_tests (closed : ∀ s, subst s u = u) (sn : Strong u) :
    Sem Test (shape (.atom a) (.atom b) (.atom c) (.atom e)) w (G u) :=
  G_passes (stable a) (stable b) (stable c) (stable e) (free_test _) (free_test _) closed sn

end FrontierResearch.SProbe
