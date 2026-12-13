import FrontierResearch.Counter.Equivalence

namespace FrontierResearch.Counter
open Trace hiding n

def once : Program := [(1,.dec,0,0)]
def twice : Program := [(1,.dec,0,2),(2,.dec,0,0)]
def zeroOnly : Program := [(1,.zero,0,0)]
def forever : Program := [(1,.inc,1,1)]

theorem once_iff (n : Nat) : Accept once n ↔ 0 < n := by
  constructor
  · intro h
    cases h with
    | step e a _ =>
      simp [once] at e
      rcases e with ⟨rfl,rfl,rfl⟩
      exact a
  · exact fun h => .step List.mem_cons_self h .done

theorem twice_one : ¬ Accept twice 1 := by
  intro h
  cases h with
  | step e a h =>
    simp [twice] at e
    rcases e with ⟨rfl,rfl,rfl⟩
    cases h with
    | step e' a' _ =>
      simp [twice] at e'
      rcases e' with ⟨rfl,rfl,rfl⟩
      exact (Nat.lt_irrefl 0) a'

theorem zero_iff (n : Nat) : Accept zeroOnly n ↔ n = 0 := by
  constructor
  · intro h
    cases h with
    | step e a _ =>
      simp [zeroOnly] at e
      rcases e with ⟨rfl,rfl,rfl⟩
      exact a
  · exact fun h => .step List.mem_cons_self h .done

theorem no_end (h : Runs forever p s) : p = 0 := by
  induction h with
  | done => rfl
  | step e _ _ ih => simp [forever] at e; omega

theorem controls :
    FiniteSafe (reduce once 0) ∧ ¬ FiniteSafe (reduce once 1) ∧
    FiniteSafe (reduce twice 1) ∧ ¬ FiniteSafe (reduce twice 2) ∧
    FiniteSafe (reduce zeroOnly 1) ∧ ¬ FiniteSafe (reduce zeroOnly 0) ∧
    FiniteSafe (reduce forever 0) := by
  have yes : Accept twice 2 := .step List.mem_cons_self (Nat.zero_lt_succ 1)
    (.step (o := .dec) (r := 0) (q := 0) (by simp [twice]) (Nat.zero_lt_succ 0) .done)
  simp [safe_iff,once_iff,twice_one,yes,zero_iff,show ¬Accept forever 0 from
    fun h => Nat.noConfusion (no_end h)]

end FrontierResearch.Counter
