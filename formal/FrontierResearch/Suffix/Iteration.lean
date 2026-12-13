import FrontierResearch.Counter.ListCode

namespace FrontierResearch.Suffix
open Counter Counter.Coding

variable {S : Type} {v : S → Regs} {n j : S → Nat}

theorem minus (h : Can v n) (k : Can v j) : Can v (fun s => n s - j s) := by
  obtain ⟨_,p,hp⟩ := h
  obtain ⟨_,q,hq⟩ := k
  exact ⟨_,p.sub q,fun _ => by rw [hp,hq]⟩

abbrev Stage (n : S → Nat) := {t : S × Nat // t.2 < n t.1}

def frame (v : S → Regs) (a : S → Nat → Nat) (t : Stage n) :=
  args (v t.val.1) t.val.2 (a t.val.1 t.val.2)

theorem outer (a : S → Nat → Nat) (h : Can v j) :
    Can (frame (n := n) v a) (fun t => j t.val.1) := by
  obtain ⟨_,p,hp⟩ := h
  exact ⟨_,p.shift,fun _ => hp _⟩

theorem count_up (a : S → Nat → Nat) (hn : Can v n) (start : Can v (fun s => a s 0))
    (step : Can (frame (n := n) v a) (fun t => a t.val.1 (t.val.2+1))) :
    Can v (fun s => a s (n s)) := by
  obtain ⟨_,p,hp⟩ := hn
  obtain ⟨_,q,hq⟩ := start
  obtain ⟨b,r,hr⟩ := step
  refine ⟨_,.loop p q r,fun s => ?_⟩
  rw [hp,hq]
  suffices ∀ k, k ≤ n s → iterate b (v s) (a s 0) k = a s k from this _ (Nat.le_refl _)
  intro k le
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate,ih (by omega)]
    exact hr ⟨(s,k),le⟩

end FrontierResearch.Suffix
