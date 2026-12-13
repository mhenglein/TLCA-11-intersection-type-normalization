import FrontierResearch.Counter.Table

namespace FrontierResearch.Counter
open Trace hiding n

abbrev Bank := List Nat
def counts (xs : Bank) : Regs := fun r => xs.count (r+1)
def allowed (P : Program) (xs : Bank) := ∀ x ∈ xs, x ∈ symbols P

theorem counts_inc (xs : Bank) (r : Nat) :
    counts ((r+1) :: xs) = update (counts xs) .inc r := by
  funext j
  by_cases h : j = r
  · subst j; simp [counts,update,put,value]
  · simp [counts,update,put,h,Ne.symm h]

theorem counts_dec {xs : Bank} (h : xs[i]? = some (r+1)) :
    counts (xs.set i 0) = update (counts xs) .dec r := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have eq := (List.getElem?_eq_some_iff.mp h).2
  funext j
  by_cases e : j = r
  · subst j; simp [counts,update,put,value,List.count_set lt,eq]
  · simp [counts,update,put,List.count_set lt,eq,e,Ne.symm e]

theorem counts_zero (xs : Bank) (r : Nat) :
    update (counts xs) .zero r = counts xs := by
  funext j
  by_cases h : j = r <;> simp [update,put,value,h]

/-- Prefix roles for position j, control and guard. The original marker at index n
is always zero. Slots above n are fixed across all rows. -/
def env (P : Program) (n : Nat) (f : Nat → Nat) :=
  ((List.range n).map fun i => Slot.mark (f i)) ++ .mark 0 :: slots P

def ctrl (P : Program) (n : Nat) := env P n (fun _ => 1)
def guard (P : Program) (n : Nat) := env P n (fun _ => 0)
def cell (P : Program) (n j : Nat) := env P n (fun i => if i = j then 2 else 0)

def Scene (P : Program) (p : Nat) (xs : Bank) (c : Code) :=
  Checks (ctrl P xs.length) c (pc p) ∧ Checks (guard P xs.length) c 0 ∧
  ∀ j x, xs[j]? = some x → Checks (cell P xs.length j) c (unit x)

theorem env_add : env P (n+1) f = .mark (f 0) :: env P n (fun i => f (i+1)) := by
  simp [env,List.range_succ_eq_map,Function.comp_def]

theorem cell_add : cell P (n+1) (j+1) = .mark 0 :: cell P n j := by
  simp [cell,env_add]
theorem cell_new : cell P (n+1) 0 = .mark 2 :: guard P n := by
  simp [cell,env_add,guard]
theorem ctrl_add : ctrl P (n+1) = .mark 1 :: ctrl P n := env_add
theorem guard_add : guard P (n+1) = .mark 0 :: guard P n := env_add

theorem env_lt (h : i < n) : (env P n f)[i]? = some (.mark (f i)) := by
  simp [env,List.getElem?_append_left,h]

theorem env_ge (h : n ≤ i) : (env P n f)[i]? = (Slot.mark 0 :: slots P)[i-n]? := by
  simp [env,List.getElem?_append_right,h]

def Fixed (P : Program) (n i : Nat) (x : Slot) := ∀ f, (env P n f)[i]? = some x

theorem fixed (op : (env P n f)[i]? = some x) (ne : ∀ a, x ≠ .mark a) :
    x ∈ slots P ∧ Fixed P n i x := by
  by_cases lt : i < n
  · rw [env_lt lt] at op
    exact (ne _ (Option.some.inj op).symm).elim
  have h := Nat.le_of_not_lt lt
  rw [env_ge h] at op
  refine ⟨?_,fun _ => (env_ge h).trans op⟩
  exact (List.mem_cons.mp (List.mem_of_getElem? op)).resolve_left (ne _)

theorem located (n : Nat) (h : x ∈ slots P) : ∃ i, Fixed P n i x := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.mem_cons_of_mem (Slot.mark 0) h)
  exact ⟨n+i,fun _ => by rw [env_ge (by omega),Nat.add_sub_cancel_left]; exact hi⟩

theorem distinct (h : (ctrl P n)[i]? = some (.mark 1))
    (k : (guard P n)[i]? = some (.mark 0)) : i < n := by
  apply Nat.lt_of_not_le
  intro l
  rw [ctrl,env_ge l] at h
  rw [guard,env_ge l,h] at k
  cases k

theorem cov (P : Program) (p : Nat) : Probe.Covered (table P p) := by
  intro xs r b a h k
  simp [table,slots,halt] at h
  obtain ⟨i,o,j,t,_,e⟩ := h
  cases o <;> simp [instruction,grow,dropUnit,testZero] at e
  all_goals
    subst xs
    simp [entries] at k
    simp [table,slots]
    grind

end FrontierResearch.Counter
