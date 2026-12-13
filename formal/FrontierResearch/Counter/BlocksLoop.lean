import FrontierResearch.Counter.Blocks

namespace FrontierResearch.Counter.Blocks

def run (r : Nat) (f : Regs → Regs) : Nat → Regs → Regs
  | 0, s => s
  | n+1, s => run r f n (f (put s r n))

def drain (r : Nat) (f : Regs → Regs) (s : Regs) := run r f (s r) s

theorem loop {f} (hf : Real f) (r : Nat) (keep : ∀ s, f s r = s r) : Real (drain r f) := by
  obtain ⟨⟨i,hi⟩,w,hw,x⟩ := hf
  constructor
  · refine ⟨i+r+1,?_⟩
    intro s j h
    unfold drain
    generalize s r = m
    induction m generalizing s with
    | zero => rfl
    | succ m ih => rw [run,ih,hi _ _ (by omega),put,if_neg (by omega)]
  · refine ⟨1+w,by omega,?_⟩
    intro a q p; rw [← Nat.add_assoc]
    let A : Program := [(a,.dec,r,a+1),(a,.zero,r,q)]
    have ha : Inside a (a+1) A := by simp [Inside,A]
    obtain ⟨B,hb,eb⟩ := x (a+1) a (by omega)
    have jn := join ha hb (by omega) (by omega)
    refine ⟨A ++ B,jn.1,?_⟩
    intro P k s
    obtain ⟨ka,kb⟩ := jn.2 P k
    unfold drain
    generalize e : s r = m
    induction m generalizing s with
    | zero => rw [split p ka,e,if_pos rfl,run]
    | succ m ih =>
      rw [split p ka,e,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,eb _ kb,run]
      exact ih _ (by rw [keep]; simp [put])

theorem drain_add {f : Regs → Regs} {r : Nat} (keep : ∀ s, f s r = s r)
    (s : Regs) (j v : Nat) (add : ∀ t, f t j = t j + v) :
    drain r f s j = if j = r then 0 else s j + s r * v := by
  unfold drain
  generalize e : s r = m
  induction m generalizing s with
  | zero => by_cases h : j = r <;> simp [run,h,e]
  | succ m ih =>
    rw [run,ih _ (by rw [keep]; simp [put])]
    split
    · rfl
    · rw [add,put,if_neg (by assumption),Nat.succ_mul]; omega

theorem inc_val (r : Nat) (s : Regs) (j : Nat) :
    inc r s j = s j + (if j = r then 1 else 0) := by
  by_cases h : j = r <;> simp [inc,put,h]

def copy (a b t : Nat) (s : Regs) :=
  drain t (inc a) (drain a (fun u => inc t (inc b u)) (clear t (clear b s)))

theorem copy_real {a b t : Nat} (ab : a ≠ b) (at' : a ≠ t) : Real (copy a b t) :=
  (((reset b).thenDo (reset t)).thenDo
    (loop ((addOne b).thenDo (addOne t)) a (by intro s; simp [inc,put,ab,at']))).thenDo
    (loop (addOne a) t (by intro s; simp [inc,put,Ne.symm at']))

theorem copy_val {a b t : Nat} (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t)
    (s : Regs) (j : Nat) :
    copy a b t s j = if j = t then 0 else if j = b then s a else s j := by
  let f := fun u => inc t (inc b u)
  have keep : ∀ u, f u a = u a := by intro u; simp [f,inc,put,ab,at']
  have h (i : Nat) := drain_add keep (clear t (clear b s)) i
    ((if i = b then 1 else 0) + (if i = t then 1 else 0))
    (by intro u; simp only [f,inc_val,Nat.add_assoc])
  unfold copy
  rw [drain_add (f := inc a) (r := t) (by intro u; simp [inc,put,Ne.symm at'])
    _ _ _ (fun u => inc_val a u j)]
  simp only [← show f = (fun u => inc t (inc b u)) from rfl,h]
  by_cases ja : j = a
  · subst j; simp [clear,put,ab,at',Ne.symm at',Ne.symm bt]
  by_cases jb : j = b
  · subst j; simp [clear,put,ab,at',ja,Ne.symm at',bt,Ne.symm bt]
  by_cases jt : j = t <;> simp [clear,put,ja,jb,jt,ab,at',Ne.symm at',Ne.symm bt]

end FrontierResearch.Counter.Blocks
