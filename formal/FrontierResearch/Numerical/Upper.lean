import FrontierResearch.Numerical.Read
import FrontierResearch.Complete

namespace FrontierResearch.Numerical
open Counter Counter.Coding

/-- Replace path bounds by a second typing in the ordinary system.
The two typings may use different contexts. Their subjects must coincide. -/
def Inclusion (e : Nat) := Proved operation 0 (okList e) ∧
  ∀ m, Proved operation e (subject m) → Proved operation 0 (subject m)

theorem inclusion_iff (e : Nat) :
    Inclusion e ↔ ∃ E, theory E = e ∧ FiniteSafe E := by
  constructor
  · rintro ⟨valid,h⟩
    obtain ⟨E,rfl⟩ := (list_iff _).mp valid
    refine ⟨E,rfl,(finite_iff E).mpr ?_⟩
    intro g x a p
    have q := h (tm x) (print_subject (m := x) ⟨g,a,p⟩)
    obtain ⟨y,k,_,_,t⟩ := (subject_iff [] _).mp q
    rw [tm_inj x y k]
    exact empty_safe t
  · rintro ⟨E,rfl,h⟩
    refine ⟨print_list E,fun m p => ?_⟩
    obtain ⟨x,rfl,_,_,t⟩ := (subject_iff E _).mp p
    exact print_subject (ordinary_complete ((finite_iff E).mp h t))

/-- n carries a subject and a proposed E-proof. k carries a syntax proof for
the input list and, if required, an ordinary proof for that same subject. -/
def compareProofs (v : Nat → Nat → Nat → Nat) (e n k : Nat) :=
  if v 0 (okList e) (first k) = 0 then
    if v e (subject (first n)) (rest n) = 0 then v 0 (subject (first n)) (rest k) else 0
  else 1

def matrix (v : Nat → Nat → Nat → Nat) (s : Regs) :=
  compareProofs v (first (s 1)) (rest (s 1)) (s 0)

theorem primitive {v : Nat → Nat → Nat → Nat}
    (impl : ∀ {e c w : Regs → Nat}, Prim e → Prim c → Prim w →
      Prim (fun s => v (e s) (c s) (w s))) : Prim (matrix v) := by
  have index := (Prim.arg 1).fst
  have packet := (Prim.arg 1).snd
  have term := (Prim.lit 6).pair packet.fst
  have syntaxOK := impl (.lit 0) ((Prim.lit 3).pair index) (Prim.arg 0).fst
  exact syntaxOK.branch ((impl index term packet.snd).branch
    (impl (.lit 0) term (Prim.arg 0).snd) (.lit 0)) (.lit 1)

theorem compare_iff {v : Nat → Nat → Nat → Nat}
    (spec : ∀ e c, Proved operation e c ↔ ∃ w, v e c w = 0) (e : Nat) :
    Inclusion e ↔ ∀ n, ∃ k, compareProofs v e n k = 0 := by
  constructor
  · rintro ⟨good,h⟩ n
    obtain ⟨p,hp⟩ := (spec _ _).mp good
    by_cases r : v e (subject (first n)) (rest n) = 0
    · obtain ⟨q,hq⟩ := (spec _ _).mp (h _ ((spec _ _).mpr ⟨_,r⟩))
      exact ⟨link p q,by simp only [compareProofs,first_link,rest_link,hp,r,hq,if_true]⟩
    · exact ⟨link p 0,by simp only [compareProofs,first_link,rest_link,hp,r,if_true,if_false]⟩
  · intro h
    constructor
    · obtain ⟨k,u⟩ := h 0
      unfold compareProofs at u
      split at u
      · exact (spec _ _).mpr ⟨_,by assumption⟩
      · contradiction
    · intro m t
      obtain ⟨w,hw⟩ := (spec _ _).mp t
      obtain ⟨k,hk⟩ := h (link m w)
      simp only [compareProofs,first_link,rest_link,hw,if_true] at hk
      split at hk
      · exact (spec _ _).mpr ⟨_,hk⟩
      · contradiction

theorem upper {v : Nat → Nat → Nat → Nat}
    (spec : ∀ e c, Proved operation e c ↔ ∃ w, v e c w = 0) (e : Nat) :
    (∃ E, theory E = e ∧ FiniteSafe E) ↔
      ∀ n, ∃ k, matrix v (args (input 0) (link e n) k) = 0 := by
  rw [← inclusion_iff,compare_iff spec]
  simp only [matrix,args,first_link,rest_link]

end FrontierResearch.Numerical
