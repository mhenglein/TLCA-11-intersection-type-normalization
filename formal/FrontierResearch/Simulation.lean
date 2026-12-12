import FrontierResearch.Complete

/-! A type-algebra criterion, stated without terms. -/
namespace FrontierResearch

/-- Successful contacts in the first algebra must lift to the second.
The witnessing context and both its types may change. Unsuccessful
applications in the first algebra impose no obligations. -/
structure Simulation (E : Theory) (R : Table → Table → Prop) : Prop where
  proj : ∀ i, R (project E i) (project [] i)
  abs : ∀ ⦃X Y⦄, R X Y → R (curry E X) (curry [] Y)
  app : ∀ ⦃X Y U V⦄, R X Y → R U V → contact X U →
    contact Y V ∧ R (product E X U) (product [] Y V)

def Simulable (E : Theory) := ∃ R, Simulation E R

private theorem tracks (s : Simulation E R) (m : Term) (t : Typed E m) :
    R (table E m) (table [] m) ∧ Typed [] m := by
  induction m with
  | var i =>
    rw [table_var, table_var]
    exact ⟨s.proj i, fun _ => .atom 0, .atom 0, .var _ _⟩
  | lam b ih =>
    obtain ⟨_,_,h⟩ := t
    obtain ⟨_,_,_,_,hb⟩ := h.view.origin
    obtain ⟨rel,g,a,ta⟩ := ih ⟨_,_,hb⟩
    have u : Has [] (push (g 0) (tailCtx g)) b a := by rw [push_tail]; exact ta
    rw [table_lam, table_lam]
    exact ⟨s.abs rel, _, _, .lam u⟩
  | app f u ih iu =>
    have meet := (contact_iff ..).mpr t
    obtain ⟨g,a,b,hf,hu⟩ := meet
    have h := s.app (ih ⟨g,_,hf⟩).1 (iu ⟨g,_,hu⟩).1 ⟨g,a,b,hf,hu⟩
    rw [table_app, table_app]
    exact ⟨h.2, (contact_iff ..).mp h.1⟩

theorem simulation_iff (E : Theory) : Safe E ↔ Simulable E := by
  constructor
  · intro safe
    refine ⟨fun X Y => ∃ m, X = table E m ∧ Y = table [] m, ?_⟩
    constructor
    · intro i
      exact ⟨.var i,(table_var ..).symm,(table_var ..).symm⟩
    · rintro _ _ ⟨m,rfl,rfl⟩
      exact ⟨.lam m,(table_lam ..).symm,(table_lam ..).symm⟩
    · rintro _ _ _ _ ⟨f,rfl,rfl⟩ ⟨u,rfl,rfl⟩ meet
      obtain ⟨_,_,t⟩ := (contact_iff ..).mp meet
      exact ⟨(contact_iff ..).mpr (ordinary_complete (safe t)),
        .app f u,(table_app ..).symm,(table_app ..).symm⟩
  · rintro ⟨_,s⟩ g m a t
    exact (ordinary_iff m).mp (tracks s m ⟨g,a,t⟩).2

end FrontierResearch
