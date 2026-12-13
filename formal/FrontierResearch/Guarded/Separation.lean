import FrontierResearch.Guarded.Preservation
import FrontierResearch.Guarded.Layers

namespace FrontierResearch.Guarded

private theorem lamPath (h : Steps m n) :
    ∀ b, m = .lam b → ∃ c, n = .lam c ∧ Steps b c := by
  induction h with
  | refl => exact fun _ e => ⟨_,e,.refl _⟩
  | cons s _ ih =>
    rintro b rfl
    cases s with
    | lam st =>
      obtain ⟨c,e,p⟩ := ih _ rfl
      exact ⟨c,e,.cons st p⟩

/-- An application path either decomposes componentwise or contains
a first contraction of the entire application. -/
private theorem appPath (h : Steps m n) : ∀ f u, m = .app f u →
    (∃ g v, n = .app g v ∧ Steps f g ∧ Steps u v) ∨
    (∃ b a, Steps m (.app (.lam b) a) ∧ Steps (inst b a) n) := by
  induction h with
  | refl => exact fun _ _ e => .inl ⟨_,_,e,.refl _,.refl _⟩
  | cons s _ ih =>
    rintro f u rfl
    cases s with
    | beta => exact .inr ⟨_,_,.refl _,by assumption⟩
    | left st =>
      rcases ih _ _ rfl with ⟨g,v,e,p,q⟩ | ⟨b,a,p,q⟩
      · exact .inl ⟨g,v,e,.cons st p,q⟩
      · exact .inr ⟨b,a,.cons (.left st) p,q⟩
    | right st =>
      rcases ih _ _ rfl with ⟨g,v,e,p,q⟩ | ⟨b,a,p,q⟩
      · exact .inl ⟨g,v,e,p,.cons st q⟩
      · exact .inr ⟨b,a,.cons (.right st) p,q⟩

private theorem project (h : Weak m) (s : Step m (.app f u)) (p : Steps (.app f u) m) :
    ∃ g v, m = .app g v ∧ Steps f g ∧ Steps u v := by
  rcases appPath p _ _ rfl with out | ⟨b,a,pre,post⟩
  · exact out
  · obtain ⟨k,w⟩ := h
    have path := Steps.cons s pre
    exact (no_root_return ⟨k,w.path path⟩ (post.trans path)).elim

theorem no_loop (h : Has rules g m a) (s : Step m n) (p : Steps n m) : False := by
  induction m generalizing g a n with
  | var => cases s
  | lam b ih =>
    cases s with
    | lam st =>
      obtain ⟨c,e,k⟩ := lamPath p _ rfl
      cases e
      obtain ⟨_,_,_,_,body⟩ := h.view.origin
      exact ih body st k
  | app f u hf hu =>
    obtain ⟨_,_,tf,tu⟩ := h.inputs
    cases s with
    | beta => exact no_root_return (weak_head h) p
    | left st =>
      obtain ⟨_,_,e,k,_⟩ := project (weak_head h) (.left st) p
      cases e
      exact hf tf st k
    | right st =>
      obtain ⟨_,_,e,_,k⟩ := project (weak_head h) (.right st) p
      cases e
      exact hu tu st k

theorem no_cycle : ¬ ReachesCycle rules := by
  rintro ⟨_,_,_,_,_,t,stem,step,back⟩
  exact no_loop (preserve_all t stem) step back

/-- Negative answer to Q018. Both sides concern the very same finite theory. -/
theorem separation : ¬ FiniteSafe rules ∧ ¬ ReachesCycle rules :=
  ⟨unsafe_rules,no_cycle⟩

theorem no_complete_cycle_test :
    ¬ ∀ E : Theory, ¬ FiniteSafe E → ReachesCycle E :=
  fun complete => separation.2 (complete rules separation.1)

theorem no_omega : ¬ ReachesOmega rules :=
  fun h => no_cycle (reaches_omega_cycle h)

end FrontierResearch.Guarded
