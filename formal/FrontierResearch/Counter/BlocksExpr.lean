import FrontierResearch.Counter.BlocksLoop

namespace FrontierResearch.Counter.Blocks

/-- Only the result cell and larger cells may be overwritten. -/
def Computes (v : Nat → Nat) (k : Nat) (f : Regs → Nat) (F : Regs → Regs) :=
  Real F ∧ ∀ s, F s k = f (s ∘ v) ∧ ∀ j, j < k → F s j = s j

def Built (f : Regs → Nat) :=
  ∀ (v : Nat → Nat) (k : Nat), (∀ i, v i < k) → ∃ F, Computes v k f F

theorem const_built (m : Nat) : Built (fun _ => m) := by
  intro v k bound
  induction m with
  | zero =>
    refine ⟨clear k,reset k,fun s => ⟨by simp [clear,put],?_⟩⟩
    intro j h; simp [clear,put,show j ≠ k by omega]
  | succ m ih =>
    obtain ⟨F,hF,y⟩ := ih
    refine ⟨_,hF.thenDo (addOne k),fun s => ⟨?_,?_⟩⟩
    · simp [inc,put,(y s).1]
    · intro j h; simp [inc,put,show j ≠ k by omega,(y s).2 j h]

def inner (v : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => k
  | 1 => k+2
  | i+2 => v i

def updateBody (k : Nat) (B : Regs → Regs) (s : Regs) :=
  inc (k+2) (copy (k+3) k (k+4) (B s))

variable {v : Nat → Nat} {k : Nat} {b : Regs → Nat} {B : Regs → Regs}

theorem body_facts (hb : Computes (inner v k) (k+3) b B) (s : Regs) :
    updateBody k B s k = b (s ∘ inner v k) ∧
    updateBody k B s (k+2) = s (k+2)+1 ∧
    updateBody k B s (k+1) = s (k+1) ∧
    ∀ j, j < k → updateBody k B s j = s j := by
  have cp (j : Nat) := copy_val (a := k+3) (b := k) (t := k+4)
    (by omega) (by omega) (by omega) (B s) j
  obtain ⟨e,h⟩ := hb.2 s
  refine ⟨?_,?_,?_,?_⟩
  · simp [updateBody,inc,put,cp,e]
  · simp [updateBody,inc,put,cp,h (k+2) (by omega)]
  · simp [updateBody,inc,put,cp,h (k+1) (by omega)]
  · intro j lt
    simp [updateBody,inc,put,cp,h j (by omega),show j ≠ k+2 by omega,
      show j ≠ k+4 by omega,show j ≠ k by omega]

theorem body_run (bound : ∀ i, v i < k) (hb : Computes (inner v k) (k+3) b B)
    (s : Regs) (z m : Nat) (t : Regs) (i : Nat)
    (acc : t k = iterate b (s ∘ v) z i) (idx : t (k+2) = i)
    (low : ∀ j, j < k → t j = s j) :
    let u := run (k+1) (updateBody k B) m t
    u k = iterate b (s ∘ v) z (i+m) ∧ ∀ j, j < k → u j = s j := by
  induction m generalizing t i with
  | zero => exact ⟨acc,low⟩
  | succ m ih =>
    rw [run,show i+(m+1)=i+1+m by omega]
    let u := put t (k+1) m
    have env : u ∘ inner v k = args (s ∘ v) i (iterate b (s ∘ v) z i) := by
      funext j
      match j with
      | 0 => simp [u,inner,put,args,acc]
      | 1 => simp [u,inner,put,args,idx]
      | j+2 =>
        have lt := bound j
        simp [u,inner,put,args,show v j ≠ k+1 by omega,low _ lt]
    obtain ⟨a,h,_,l⟩ := body_facts hb u
    refine ih (updateBody k B u) (i+1) ?_ ?_ ?_
    · rw [a,env,iterate]
    · rw [h]; simp [u,put,idx]
    · intro j lt; rw [l _ lt]; simp [u,put,show j ≠ k+1 by omega,low _ lt]

theorem loop_built {n z b : Regs → Nat} (hn : Built n) (hz : Built z) (hb : Built b) :
    Built (fun s => iterate b s (z s) (n s)) := by
  intro v k bound
  obtain ⟨Z,rz,ez⟩ := hz v k bound
  obtain ⟨D,rd,ed⟩ := hn v (k+1) (by intro i; have := bound i; omega)
  obtain ⟨B,hB⟩ := hb (inner v k) (k+3) (by
    intro i
    match i with
    | 0 | 1 => simp [inner]
    | i+2 => have := bound i; simp [inner]; omega)
  have rb : Real (updateBody k B) :=
    (hB.1.thenDo (copy_real (by omega) (by omega))).thenDo (addOne (k+2))
  have iters := loop rb (k+1) (fun s => (body_facts hB s).2.2.1)
  let init := fun s => clear (k+2) (D (Z s))
  have ri : Real init := (rz.thenDo rd).thenDo (reset (k+2))
  refine ⟨_,ri.thenDo iters,?_⟩
  intro s
  have same : Z s ∘ v = s ∘ v := funext (fun i => (ez s).2 _ (bound i))
  have count : init s (k+1) = n (s ∘ v) := by simp [init,clear,put,(ed (Z s)).1,same]
  have acc : init s k = z (s ∘ v) := by
    simp [init,clear,put,(ed (Z s)).2 k (by omega),(ez s).1]
  have low : ∀ j, j < k → init s j = s j := by
    intro j lt
    simp [init,clear,put,show j ≠ k+2 by omega,(ed (Z s)).2 j (by omega),(ez s).2 _ lt]
  have ok := body_run bound hB s (z (s ∘ v)) (init s (k+1)) (init s) 0 acc
    (by simp [init,clear,put]) low
  simp only [Nat.zero_add] at ok
  exact ⟨ok.1.trans (by rw [count]),ok.2⟩

theorem built {f} (hf : Prim f) : Built f := by
  induction hf with
  | lit m => exact const_built m
  | arg i =>
    intro v k bound
    have h := bound i
    refine ⟨copy (v i) k (k+1),copy_real (by omega) (by omega),?_⟩
    intro s
    have cp := copy_val (a := v i) (b := k) (t := k+1) (by omega) (by omega) (by omega) s
    refine ⟨by simp [cp],?_⟩
    intro j lt; simp [cp,show j ≠ k+1 by omega,show j ≠ k by omega]
  | succ _ ih =>
    intro v k bound
    obtain ⟨F,hF,y⟩ := ih v k bound
    refine ⟨_,hF.thenDo (addOne k),fun s => ⟨?_,?_⟩⟩
    · simp [inc,put,(y s).1]
    · intro j h; simp [inc,put,show j ≠ k by omega,(y s).2 j h]
  | loop _ _ _ hn hz hb => exact loop_built hn hz hb

end FrontierResearch.Counter.Blocks
