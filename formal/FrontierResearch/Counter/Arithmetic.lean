import FrontierResearch.Counter.Machine

namespace FrontierResearch.Counter

def repeatN (b : Nat → Nat → Nat) (z : Nat) : Nat → Nat
  | 0 => z
  | i+1 => b i (repeatN b z i)

def skip2 (s : Regs) : Regs := fun i => s (i+2)

namespace Prim
variable {f g h : Regs → Nat}

theorem ext (hf : Prim f) (e : ∀ s, f s = g s) : Prim g := (funext e) ▸ hf

def up2 (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k+2 => r k + 2

theorem ren (hf : Prim f) (r : Nat → Nat) : Prim (fun s => f (s ∘ r)) := by
  induction hf generalizing r with
  | lit n => exact lit _
  | arg i => exact arg _
  | succ _ ih => exact succ (ih r)
  | @loop n z b _ _ _ hn hz hb =>
    refine (loop (hn r) (hz r) (hb (up2 r))).ext ?_
    intro s
    change _ = iterate b (s ∘ r) (z (s ∘ r)) (n (s ∘ r))
    generalize n (s ∘ r) = k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [iterate,ih]
      congr 1
      funext i
      match i with
      | 0 | 1 | _+2 => rfl

theorem shift (hf : Prim f) : Prim (fun s => f (skip2 s)) :=
  hf.ren (fun i => i+2)

theorem recN (b : Regs → Nat → Nat → Nat) (hn : Prim f) (hz : Prim g)
    (hb : Prim (fun s => b (skip2 s) (s 1) (s 0))) :
    Prim (fun s => repeatN (b s) (g s) (f s)) := by
  refine (loop hn hz hb).ext ?_
  intro s
  generalize f s = k
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate,repeatN,ih]; rfl

theorem add (hf : Prim f) (hg : Prim g) : Prim (fun s => f s + g s) := by
  refine (recN (fun _ _ a => a+1) hg hf (succ (arg 0))).ext ?_
  intro s
  generalize g s = n
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatN,ih]; rfl

theorem mul (hf : Prim f) (hg : Prim g) : Prim (fun s => f s * g s) := by
  refine (recN (fun s _ a => a + f s) hg (lit 0) ((arg 0).add hf.shift)).ext ?_
  intro s
  generalize g s = n
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatN,ih,Nat.mul_succ]

theorem pred (hf : Prim f) : Prim (fun s => (f s).pred) := by
  refine (recN (fun _ i _ => i) hf (lit 0) (arg 1)).ext ?_
  intro s
  cases f s <;> rfl

theorem sub (hf : Prim f) (hg : Prim g) : Prim (fun s => f s - g s) := by
  refine (recN (fun _ _ a => a.pred) hg hf (arg 0).pred).ext ?_
  intro s
  generalize g s = n
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatN,ih,Nat.sub_succ]

theorem branch (hf : Prim f) (hg : Prim g) (hh : Prim h) :
    Prim (fun s => if f s = 0 then g s else h s) := by
  refine (recN (fun s _ _ => h s) hf hg hh.shift).ext ?_
  intro s
  cases f s <;> simp [repeatN]

theorem le (hf : Prim f) (hg : Prim g) (hh : Prim h) {u : Regs → Nat} (hu : Prim u) :
    Prim (fun s => if f s ≤ g s then h s else u s) :=
  ((hf.sub hg).branch hh hu).ext (fun _ => by simp [Nat.sub_eq_zero_iff_le])

theorem eq (hf : Prim f) (hg : Prim g) (hh : Prim h) {u : Regs → Nat} (hu : Prim u) :
    Prim (fun s => if f s = g s then h s else u s) :=
  (hf.le hg (hg.le hf hh hu) hu).ext (fun s => by split <;> split <;> simp_all <;> omega)

end Prim

/-- Positive pairing. The empty list can therefore use zero. -/
def link (a b : Nat) := (a+b)*(a+b)+a+1
def rootStep (i a : Nat) := if (a+1)*(a+1) ≤ i+1 then a+1 else a
def root (n : Nat) := repeatN rootStep 0 n

theorem square (n : Nat) : root n * root n ≤ n ∧ n < (root n+1)*(root n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : root (n+1) = rootStep n (root n) := rfl
    rw [e,rootStep]
    split
    · have := Nat.mul_self_lt_mul_self (show root n+1 < root n+1+1 by omega)
      omega
    · omega

theorem root_link (a b : Nat) : root (link a b - 1) = a+b := by
  simp only [link,Nat.add_sub_cancel]
  have h := square ((a+b)*(a+b)+a)
  have k : (a+b)*(a+b)+a < (a+b+1)*(a+b+1) := by
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_self_le_mul_self lt
    simp only [Nat.succ_eq_add_one] at this
    omega
  · apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_self_le_mul_self lt
    simp only [Nat.succ_eq_add_one] at this
    omega

def first (n : Nat) := n-1 - root (n-1) * root (n-1)
def rest (n : Nat) := root (n-1) - first n

@[simp] theorem first_link (a b : Nat) : first (link a b) = a := by
  rw [first,root_link,link]; omega
@[simp] theorem rest_link (a b : Nat) : rest (link a b) = b := by
  rw [rest,root_link,first_link]; omega

theorem rest_lt (a b : Nat) : b < link a b := by
  unfold link; have := Nat.le_mul_self (a+b); omega

namespace Prim
variable {f g : Regs → Nat}

theorem pair (hf : Prim f) (hg : Prim g) : Prim (fun s => link (f s) (g s)) :=
  (((hf.add hg).mul (hf.add hg)).add hf).succ

theorem sqrt (hf : Prim f) : Prim (fun s => root (f s)) := by
  have u := (arg 0).succ
  exact recN (fun _ => rootStep) hf (lit 0) ((u.mul u).le (arg 1).succ u (arg 0))

theorem fst (hf : Prim f) : Prim (fun s => first (f s)) :=
  let t := hf.sub (lit 1)
  t.sub (t.sqrt.mul t.sqrt)

theorem snd (hf : Prim f) : Prim (fun s => rest (f s)) :=
  (hf.sub (lit 1)).sqrt.sub hf.fst
end Prim

end FrontierResearch.Counter
