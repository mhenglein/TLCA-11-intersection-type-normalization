import FrontierResearch.Numerical.Upper
import OneRedex.Controls

namespace FrontierResearch.Numerical
open Counter Counter.Coding

theorem no_list_one : ¬ ∃ E, 1 = theory E := by
  rintro ⟨E,e⟩
  cases E with
  | nil => contradiction
  | cons p E =>
    change link 0 0 = link (link (ty p.1) (ty p.2)) (theory E) at e
    have d := (link_eq.mp e).1
    exact Nat.succ_ne_zero _ d.symm

theorem examples :
    Inclusion 0 ∧ ¬ Inclusion 1 ∧ ¬ Inclusion (theory bad) ∧
    Proved operation (theory bad) (subject (tm omegaTerm)) ∧
    ¬ Proved operation 0 (subject (tm omegaTerm)) ∧
    ∀ i, Proved operation 0 (subject (tm (.var i))) := by
  have omega : Proved operation (theory bad) (subject (tm omegaTerm)) :=
    print_subject ⟨(fun _ => .atom 0),_,omega_typable _⟩
  have impossible (h : Proved operation 0 (subject (tm omegaTerm))) : False := by
    obtain ⟨m,e,_,_,t⟩ := (subject_iff [] _).mp h
    rw [← tm_inj _ _ e] at t
    exact not_strong_omega (empty_safe t)
  exact ⟨(inclusion_iff _).mpr ⟨[],rfl,(finite_iff _).mpr empty_safe⟩,
    fun h => no_list_one ((list_iff _).mp h.1),fun h => impossible (h.2 _ omega),
    omega,impossible,fun i => print_subject (E := []) ⟨(fun _ => .atom 0),_,.var _ i⟩⟩

end FrontierResearch.Numerical
