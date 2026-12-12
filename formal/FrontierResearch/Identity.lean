import FrontierResearch.Basis
import OneRedex.Guard

/-! Transfer the one-call theorem to a condition on type tables only. -/
namespace FrontierResearch

/-- A single output shape suffices. The identity requires no conversion. -/
def Marked (X : Family) (E : Theory) : Prop :=
  ∃ d, Bundle d ∧ X E defaultCtx (.arr d target)

def RestrictedTest (E : Theory) : Prop :=
  ∀ X, Basis 0 .full X → Marked X E → AcceptsUnit X []

def Probe (E : Theory) : Prop :=
  ∀ ⦃f⦄, width f = 0 → Normal f → Typed E (.app f ident) → Strong (.app f ident)

theorem Safe.identity (safe : Safe E) : IdentityTest E := by
  intro X gen accepts
  obtain ⟨m,rfl,w,_,_⟩ := gen.realize
  have closed : width m = 0 := by omega
  obtain ⟨_,_,t⟩ := (accepts_iff closed E).mp accepts
  exact (accepts_iff closed []).mpr (ordinary_complete (safe t))

theorem IdentityTest.probe (test : IdentityTest E) : Probe E := by
  intro f w nf t
  have gen := (basis_of_normal f (Nat.le_of_eq w) nf).1
  have yes := test _ gen ((accepts_iff w E).mpr t)
  exact (ordinary_iff _).mp ((accepts_iff w []).mp yes)

theorem Probe.restricted (test : Probe E) : RestrictedTest E := by
  intro X gen marked
  obtain ⟨f,rfl,w,nf,_⟩ := gen.realize
  have closed : width f = 0 := by omega
  obtain ⟨d,hd,h⟩ := marked
  have t : Typed E (.app f ident) := ⟨_,_,.app h (hd.identity _ _)⟩
  exact (accepts_iff closed []).mpr (ordinary_complete (test closed nf t))

theorem RestrictedTest.safe (test : RestrictedTest E) : Safe E := by
  intro g m a t
  obtain ⟨w,nf,marked,_,reflect⟩ := make_probe (m := m) (E := E) ⟨g,a,t⟩
  have yes := test _ (basis_of_normal (probeFn m) (Nat.le_of_eq w) nf).1 marked
  exact reflect ((ordinary_iff _).mp ((accepts_iff w []).mp yes))

theorem probe_iff (E) : Safe E ↔ Probe E :=
  ⟨fun s => s.identity.probe, fun t => t.restricted.safe⟩

theorem identity_iff (E) : Safe E ↔ IdentityTest E :=
  ⟨Safe.identity,fun t => t.probe.restricted.safe⟩

theorem restricted_iff (E) : Safe E ↔ RestrictedTest E :=
  ⟨fun s => s.identity.probe.restricted,RestrictedTest.safe⟩

theorem tlca11 (E) : FiniteSafe E ↔ RestrictedTest E :=
  (finite_iff E).trans (restricted_iff E)

end FrontierResearch
