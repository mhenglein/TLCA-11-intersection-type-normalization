import FrontierResearch.Counter.Arithmetic

namespace FrontierResearch.Choices
open Counter

abbrev State := Nat × Regs

/-- With a fixed source label, a disabled edge merely wastes the choice. -/
def fire (e : Edge) (p : Nat) (s : Regs) : State :=
  let (l,o,r,q) := e
  if p = l then
    let go := (q,update s o r)
    match o with
    | .inc => go
    | .zero => if s r = 0 then go else (p,s)
    | .dec => if s r = 0 then (p,s) else go
  else (p,s)

def select : Program → Nat → Nat → Regs → State
  | [], _, p,s => (p,s)
  | e::L, i, p,s => if i = 0 then fire e p s else select L (i-1) p s

def advance (P : Program) (i p : Nat) (s : Regs) :=
  if p = 0 then (p,s) else select P i p s

def run (P : Program) (k p : Nat) (s : Regs) : Nat → Nat
  | 0 => p
  | d+1 =>
    let z := advance P (first k) p s
    run P (rest k) z.1 z.2 d

theorem back {P L : Program} (sub : ∀ e ∈ L, e ∈ P) (i p s)
    (h : Runs P (select L i p s).1 (select L i p s).2) : Runs P p s := by
  induction L generalizing i with
  | nil => exact h
  | cons e l ih =>
    simp only [select] at h
    split at h
    · obtain ⟨a,o,r,q⟩ := e
      have mem := sub (a,o,r,q) List.mem_cons_self
      simp only [fire] at h
      split at h
      · subst p
        cases o with
        | inc => exact .step mem trivial h
        | dec =>
          change Runs P (if s r = 0 then (a,s) else (q,update s .dec r)).1
            (if s r = 0 then (a,s) else (q,update s .dec r)).2 at h
          split at h
          · exact h
          · exact .step mem (Nat.pos_of_ne_zero (by assumption)) h
        | zero =>
          change Runs P (if s r = 0 then (q,update s .zero r) else (a,s)).1
            (if s r = 0 then (q,update s .zero r) else (a,s)).2 at h
          split at h
          · exact .step mem (by assumption) h
          · exact h
      · exact h
    · exact ih (fun e m => sub e (List.mem_cons_of_mem _ m)) _ h

theorem sound (h : run P k p s d = 0) : Runs P p s := by
  induction d generalizing k p s with
  | zero => change p = 0 at h; subst p; exact .done
  | succ d ih =>
    rw [run] at h
    have a := ih h
    unfold advance at a
    split at a
    · exact a
    · exact back (fun _ e => e) _ _ _ a

theorem index (h : (p,o,r,q) ∈ P) (ok : enabled o (s r)) :
    ∃ i, select P i p s = (q,update s o r) := by
  induction P with
  | nil => cases h
  | cons e l ih =>
    rcases List.mem_cons.mp h with h|h
    · subst e
      refine ⟨0,?_⟩
      cases o <;> simp_all [select,fire,enabled,Nat.ne_of_gt]
    · obtain ⟨i,k⟩ := ih h
      exact ⟨i+1,by simpa [select] using k⟩

theorem pad (P k s d) : run P k 0 s d = 0 := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simpa [run,advance] using ih (rest k)

theorem complete (a : Runs P p s) : ∃ k, ∀ d, k ≤ d → run P k p s d = 0 := by
  induction a with
  | done => exact ⟨0, fun d _ => pad _ _ _ d⟩
  | @step p o r q s mem ok _ ih =>
    by_cases h : p = 0
    · subst p; exact ⟨0,fun d _ => pad _ _ _ d⟩
    obtain ⟨i,hi⟩ := index mem ok
    obtain ⟨k,hk⟩ := ih
    refine ⟨link i k,fun d le => ?_⟩
    have lt := rest_lt i k
    cases d with
    | zero => omega
    | succ d =>
      simp only [run,advance,if_neg h,first_link,rest_link,hi]
      exact hk _ (by omega)

end FrontierResearch.Choices
