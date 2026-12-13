import FrontierResearch.Marker.Sound

namespace FrontierResearch.Marker
open Trace

/-- The real operator types contain only the distinguished atom. -/
def Pure : Ty → Prop
  | .atom i => i = 0
  | .arr a b | .meet a b => Pure a ∧ Pure b

theorem pure_actual (x : Slot) : Pure (actual x) := by
  cases x <;> simp [actual,Pure,Y,K,H,W,N,n]

theorem pure_curry (xs : List Slot) (h : Pure a) : Pure (Trace.curry actual xs a) := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih => exact ih (a := .arr (actual x) a) ⟨pure_actual x,h⟩

theorem pure_U (s : Instance) : Pure (U s) :=
  pure_curry s.slots (a := .arr Y N) (by simp [Pure,Y,H,N,n])

theorem transfer (hn : v 0 = Point Inert) (h : Pure a) :
    Sem v a = Point (Real a) := by
  induction a with
  | atom i =>
    obtain rfl : i = 0 := h
    exact hn
  | arr a b ia ib =>
    rw [Sem, ia h.1, ib h.2]
    funext w m
    exact propext point_arrow
  | meet a b ia ib =>
    rw [Sem,ia h.1,ib h.2]
    funext w m
    exact propext ⟨fun k s hs => ⟨k.1 s hs,k.2 s hs⟩,
      fun k => ⟨fun s hs => (k s hs).1,fun s hs => (k s hs).2⟩⟩

theorem safe_of_observations (hv : ∀ i, Good (v i)) (hn : v 0 = Point Inert)
    (obs : ∀ w m, Sem v (T s) w m → Point (Real (U s)) w m) :
    Safe (equations s) := by
  apply Valid.safe _ hv
  intro a b e
  obtain ⟨rfl,rfl⟩ := (show a = T s ∧ b = .meet (T s) (U s) by
    simpa [equations] using e)
  rw [Sem,transfer hn (pure_U _)]
  funext w m
  exact propext ⟨fun h => ⟨h,obs w m h⟩,And.left⟩

end FrontierResearch.Marker
