import FrontierResearch.OneEquation.Select
import FrontierResearch.Cube.Safety
import OneRedex.Guard

namespace FrontierResearch.OneEquation
open Cube Numerical

/-- A judgment whose subject can be recovered by reduction. It need
not be possible to type that reduct in the packed theory. -/
def Reaches (E : Theory) (m : Term) (a : Ty) : Prop :=
  ∃ n, Has [pack E] decode n a ∧ Steps n m

theorem direct (h : Has [pack E] decode m a) : Reaches E m a :=
  ⟨_, h, .refl _⟩

theorem Reaches.apply (f : Reaches E m (.arr a b)) (x : Reaches E u a) :
    Reaches E (.app m u) b := by
  obtain ⟨_,p,s⟩ := f
  obtain ⟨_,q,t⟩ := x
  exact ⟨_, .app p q, s.under_app t⟩

theorem Reaches.use (h : Reaches E m a) (e : includeTy a b ∈ E) :
    Reaches E m b := by
  obtain ⟨_,p,s⟩ := h
  obtain ⟨_,q,t⟩ := select e p
  exact ⟨_, .right q, t.trans s⟩

theorem Reaches.strong (h : Reaches E m a) (ok : FiniteSafe [pack E]) : Strong m := by
  obtain ⟨_,p,s⟩ := h
  exact strong_of_steps s ((finite_iff _).mp ok p)

/-- Only ordinary leaves use meet introduction. Perform it before
changing the subject. Application needs no agreement of expansions. -/
theorem tree (t : Tree) (i : Nat) (sub : ∀ p ∈ t.code i, p ∈ E) :
    Reaches E t.term (node i) := by
  induction t generalizing i with
  | S =>
    apply Reaches.use (a := sPrint (8*i)) _ (sub _ List.mem_cons_self)
    exact direct (.pair s_typing s_typing)
  | K =>
    apply Reaches.use (a := kPrint (8*i)) _ (sub _ List.mem_cons_self)
    exact direct (.pair k_typing k_typing)
  | app f u l r =>
    have hf := l (i+1) (fun _ p => sub _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl p))))
    have hu := r (i+1+f.count)
      (fun _ p => sub _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr p))))
    exact (hf.use (sub _ List.mem_cons_self)).apply hu

theorem tree_iff (t : Tree) (i : Nat) :
    FiniteSafe [pack (t.code i)] ↔ FiniteSafe (t.code i) :=
  ⟨fun h => (t.safe_iff i).mpr ((tree t i (fun _ p => p)).strong h), safe⟩

theorem strong_iff (t : Tree) (i : Nat) :
    FiniteSafe [pack (t.code i)] ↔ Strong t.term :=
  (tree_iff t i).trans (t.safe_iff i)

end FrontierResearch.OneEquation
