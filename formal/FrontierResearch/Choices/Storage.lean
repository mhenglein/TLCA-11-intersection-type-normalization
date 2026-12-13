import FrontierResearch.Choices.Run
import FrontierResearch.Suffix.Iteration

namespace FrontierResearch.Choices
open Counter Counter.Coding

def save : Nat → Regs → Nat
  | 0, _ => 0
  | b+1, s => link (s b) (save b s)

def pack (b : Nat) (a : State) := link a.1 (save b a.2)

def fits (b : Nat) (P : Program) := ∀ e ∈ P, e.2.2.1 < b

theorem finite (P : Program) : ∃ b, fits b P := by
  induction P with
  | nil => exact ⟨0,fun _ h => by cases h⟩
  | cons e l ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max (e.2.2.1+1) b,fun x a => ?_⟩
    rcases List.mem_cons.mp a with eq|m
    · subst x; exact Nat.le_max_left _ _
    · exact Nat.lt_of_lt_of_le (h _ m) (Nat.le_max_right _ _)

variable {S : Type} {v : S → Regs} {s : S → Regs} {p i k : S → Nat}

theorem save_all (h : ∀ r, r < b → Can v (fun t => s t r)) :
    Can v (fun t => save b (s t)) := by
  induction b with
  | zero => exact .lit 0
  | succ b ih => exact (h b (by omega)).pair (ih fun r hr => h r (by omega))

theorem read_reg (h : Can v (fun t => save b (s t))) (hr : r < b) :
    Can v (fun t => s t r) := by
  induction b with
  | zero => omega
  | succ b ih =>
    simp only [save] at h
    by_cases a : r = b
    · subst r; exact h.left
    · exact ih h.right (by omega)

theorem write_reg (h : Can v (fun t => save b (s t))) (hr : r < b) (o : Op) :
    Can v (fun t => save b (update (s t) o r)) := by
  apply save_all
  intro j hj
  simp only [update,put]
  by_cases a : j = r
  · subst j
    simp only [if_true]
    have k := read_reg h hr
    cases o with
    | inc => exact k.add (.lit 1)
    | dec => exact Suffix.minus k (.lit 1)
    | zero => exact k
  · simp only [if_neg a]
    exact read_reg h hj

theorem branch {x y : S → State} (hi : Can v i) (hk : Can v k)
    (a : Can v (fun t => pack b (x t))) (d : Can v (fun t => pack b (y t))) :
    Can v (fun t => pack b (if i t = k t then x t else y t)) :=
  (hi.ifEq hk a d).ext (fun _ => by split <;> rfl)

theorem fire_code (e : Edge) (ok : e.2.2.1 < b)
    (hp : Can v p) (h : Can v (fun t => save b (s t))) :
    Can v (fun t => pack b (fire e (p t) (s t))) := by
  obtain ⟨l,o,r,q⟩ := e
  have hr : r < b := ok
  have same : Can v (fun t => pack b (p t,s t)) := hp.pair h
  have go : Can v (fun t => pack b (q,update (s t) o r)) :=
    (Can.lit q).pair (write_reg h hr o)
  have x := read_reg h hr
  cases o with
  | inc => exact branch hp (.lit l) go same
  | zero => exact branch hp (.lit l) (branch x (.lit 0) go same) same
  | dec => exact branch hp (.lit l) (branch x (.lit 0) same go) same

theorem select_code (ok : fits b P) (hi : Can v i)
    (hp : Can v p) (h : Can v (fun t => save b (s t))) :
    Can v (fun t => pack b (select P (i t) (p t) (s t))) := by
  induction P generalizing i with
  | nil => exact hp.pair h
  | cons e l ih =>
    exact branch hi (.lit 0) (fire_code e (ok _ List.mem_cons_self) hp h)
      (ih (fun _ a => ok _ (List.mem_cons_of_mem _ a)) (Suffix.minus hi (.lit 1)))

end FrontierResearch.Choices
