import FrontierResearch.Choices.Storage

namespace FrontierResearch.Choices
open Counter Counter.Coding Suffix

abbrev Tape := Nat × State

def tick (P : Program) (x : Tape) : Tape :=
  (rest x.1,advance P (first x.1) x.2.1 x.2.2)

def code (b : Nat) (x : Tape) := link x.1 (pack b x.2)

theorem tick_code {S : Type} {v : S → Regs} {x : S → Tape} (ok : fits b P)
    (h : Can v (fun t => code b (x t))) :
    Can v (fun t => code b (tick P (x t))) := by
  unfold code pack at h
  obtain ⟨_,k,hk⟩ := h.left
  have l : Can v (fun t => first (x t).1) := ⟨_,k.fst,fun _ => by rw [hk]⟩
  have r : Can v (fun t => rest (x t).1) := ⟨_,k.snd,fun _ => by rw [hk]⟩
  have p := h.right.left
  have a : Can v (fun t => pack b (x t).2) := h.right
  exact r.pair (branch p (.lit 0) a (select_code (s := fun t => (x t).2.2) ok l p h.right.right))

def start (s : Regs) : Tape := (s 0,1,input (s 1))

theorem start_code (b) : Can id (fun s => code b (start s)) := by
  have a (j) : Can (id : Regs → Regs) (fun s => s j) := ⟨_,.arg j,fun _ => rfl⟩
  have r : Can (id : Regs → Regs) (fun s => save b (input (s 1))) := by
    apply save_all
    intro i _
    cases i with
    | zero => exact a 1
    | succ i => exact .lit 0
  exact (a 0).pair ((Can.lit 1).pair r)

def state (P : Program) (s : Regs) : Nat → Tape
  | 0 => start s
  | d+1 => tick P (state P s d)

theorem rest_run (P s i d) :
    run P (s 0) 1 (input (s 1)) (i+d) =
      run P (state P s i).1 (state P s i).2.1 (state P s i).2.2 d := by
  induction i generalizing d with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih (d+1)

def result (P : Program) (s : Regs) := run P (s 0) 1 (input (s 1)) (s 0)

theorem primitive (P : Program) : Prim (result P) := by
  obtain ⟨b,hb⟩ := finite P
  let a := fun s d => code b (state P s d)
  let n := fun s : Regs => s 0
  have step : Can (frame (n := n) id a) (fun t => a t.val.1 (t.val.2+1)) :=
    tick_code (x := fun t : Stage n => state P t.val.1 t.val.2) hb ⟨_,.arg 0,fun _ => rfl⟩
  have h := count_up a (n := n) ⟨_,.arg 0,fun _ => rfl⟩ (start_code b) step
  unfold a code pack at h
  obtain ⟨_,p,hp⟩ := h.right.left
  apply p.ext
  intro s
  exact (hp s).trans (rest_run P s (s 0) 0).symm

theorem exact_test (P n) : Accept P n ↔ ∃ k, result P (args (input 0) n k) = 0 := by
  constructor
  · intro a
    obtain ⟨k,h⟩ := complete a
    exact ⟨k,h k (Nat.le_refl _)⟩
  · rintro ⟨k,h⟩
    exact sound (k := k) (d := k) h

def fork : Program := [(1,.inc,0,2), (1,.zero,0,0), (0,.inc,0,1)]

/-- The first choice gets stuck and the second accepts. The edge leaving
0 is immaterial. Malformed 2 decodes to the first edge, and cannot fake a win. -/
theorem controls :
    result fork (args (input 0) 0 (link 0 0)) = 2 ∧
    result fork (args (input 0) 0 (link 1 0)) = 0 ∧
    result fork (args (input 0) 0 2) = 2 ∧
    Accept fork 0 ∧ ¬ Accept [(1,.dec,0,0)] 0 ∧ ¬ Accept [] 0 := by
  refine ⟨rfl,rfl,rfl,(exact_test _ _).mpr ⟨link 1 0,rfl⟩,?_,?_⟩
  · intro h
    cases h with
    | step mem e _ =>
      simp only [List.mem_singleton,Prod.mk.injEq] at mem
      obtain ⟨_,rfl,rfl,_⟩ := mem
      exact Nat.lt_irrefl 0 e
  · intro h
    cases h with
    | step m _ _ => cases m

end FrontierResearch.Choices
