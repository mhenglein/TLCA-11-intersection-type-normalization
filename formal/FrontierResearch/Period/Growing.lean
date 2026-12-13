import FrontierResearch.Trace.Run

namespace FrontierResearch

/-! A small nonperiodic divergent term.  This is a term-level control for the
question whether an arbitrary unsafe theory must expose a finite beta cycle.
The typing theorem below only establishes unsafety; it does not claim that no
other term typable in the same theory can cycle. -/

def growA : Term := .lam (.app (.var 0) (.app (.var 0) (.var 0)))
def growM : Term := .app growA growA

def growP : Ty :=
  .meet (.atom 1) (.meet (.arr (.atom 1) (.atom 2)) (.arr (.atom 2) (.atom 3)))

def growQ : Ty :=
  .meet (.atom 4) (.meet (.arr (.atom 4) (.atom 5)) (.arr (.atom 5) (.atom 6)))

def growE : Theory := [(growP, .arr growQ (.atom 6))]

private theorem growP_parts (g : Ctx) :
    Has growE (push growP g) (.var 0) (.atom 1) ∧
    Has growE (push growP g) (.var 0) (.arr (.atom 1) (.atom 2)) ∧
    Has growE (push growP g) (.var 0) (.arr (.atom 2) (.atom 3)) := by
  exact ⟨.left (.var _ _), .left (.right (.var _ _)), .right (.right (.var _ _))⟩

private theorem growQ_parts (g : Ctx) :
    Has growE (push growQ g) (.var 0) (.atom 4) ∧
    Has growE (push growQ g) (.var 0) (.arr (.atom 4) (.atom 5)) ∧
    Has growE (push growQ g) (.var 0) (.arr (.atom 5) (.atom 6)) := by
  exact ⟨.left (.var _ _), .left (.right (.var _ _)), .right (.right (.var _ _))⟩

theorem growA_at_P : Has growE g growA (.arr growP (.atom 3)) := by
  obtain ⟨ha,hab,hbc⟩ := growP_parts g
  exact .lam (.app hbc (.app hab ha))

theorem growA_at_Q : Has growE g growA (.arr growQ (.atom 6)) := by
  obtain ⟨hd,hde,hef⟩ := growQ_parts g
  exact .lam (.app hef (.app hde hd))

theorem growA_at_P_converted : Has growE g growA growP := by
  exact .conv growA_at_Q (.symm (.given (by simp [growE])))

theorem growM_typed : Has growE defaultCtx growM (.atom 3) := by
  exact .app growA_at_P growA_at_P_converted

inductive GrowTree : Term → Prop where
  | leaf : GrowTree growA
  | app : GrowTree f → GrowTree u → GrowTree (.app f u)

def termSize : Term → Nat
  | .var _ => 1
  | .lam b => termSize b + 1
  | .app f u => termSize f + termSize u + 1

theorem growA_normal : Normal growA := by
  intro n h
  cases h with
  | lam h =>
      cases h with
      | left h => cases h
      | right h =>
          cases h with
          | left h => cases h
          | right h => cases h

theorem growTree_size_lower (h : GrowTree m) : 6 ≤ termSize m := by
  induction h with
  | leaf => decide
  | app _ _ ihf ihu => simp [termSize]; omega

theorem growTree_step {m n : Term} (hm : GrowTree m) (h : Step m n) :
    GrowTree n ∧ termSize m < termSize n := by
  induction hm generalizing n with
  | leaf => exact (growA_normal _ h).elim
  | @app f u hf hu ihf ihu =>
      cases h with
      | beta =>
          cases hf with
          | leaf =>
              simp only [inst, subst, one] at *
              exact ⟨.app hu (.app hu hu), by
                have low := growTree_size_lower hu
                simp [termSize]
                omega⟩
      | left h =>
          obtain ⟨hn,hs⟩ := ihf h
          exact ⟨.app hn hu, by simp [termSize]; omega⟩
      | right h =>
          obtain ⟨hn,hs⟩ := ihu h
          exact ⟨.app hf hn, by simp [termSize]; omega⟩

theorem growTree_steps {m n : Term} (hm : GrowTree m) (h : Steps m n) :
    GrowTree n ∧ termSize m ≤ termSize n := by
  revert hm
  induction h with
  | refl =>
      intro hm
      exact ⟨hm, Nat.le_refl _⟩
  | @cons m n u step rest ih =>
      intro hm
      obtain ⟨hn,hs⟩ := growTree_step hm step
      obtain ⟨hu,hle⟩ := ih hn
      exact ⟨hu, Nat.le_trans (Nat.le_of_lt hs) hle⟩

theorem growTree_no_cycle {m n : Term} (hm : GrowTree m) (h : Steps m n) :
    ¬ ∃ p, Step n p ∧ Steps p n := by
  rintro ⟨p,step,back⟩
  obtain ⟨hn,_⟩ := growTree_steps hm h
  obtain ⟨hp,strict⟩ := growTree_step hn step
  obtain ⟨_,back_le⟩ := growTree_steps hp back
  exact (Nat.not_lt_of_ge back_le) strict

def growSeq : Nat → Term
  | 0 => growM
  | i+1 => .app growA (growSeq i)

theorem growSeq_tree : ∀ i, GrowTree (growSeq i)
  | 0 => .app .leaf .leaf
  | i+1 => .app .leaf (growSeq_tree i)

theorem growSeq_step : ∀ i, Step (growSeq i) (growSeq (i+1))
  | 0 => by
      simp only [growSeq, growM]
      exact .beta _ _
  | i+1 => .right (growSeq_step i)

theorem Strong.no_infinite_chain (h : Strong m) (f : Nat → Term)
    (start : f 0 = m) (step : ∀ i, Step (f i) (f (i+1))) : False := by
  have aux : ∀ {x : Term}, Strong x → ∀ (f : Nat → Term),
      f 0 = x → (∀ i, Step (f i) (f (i+1))) → False := by
    intro x hx
    induction hx with
    | intro x _ ih =>
        intro f start step
        have child : Step x (f 1) := by simpa [start] using step 0
        exact ih _ child (fun i => f (i+1)) (by rfl) (by
          intro i
          simpa [Nat.add_assoc] using step (i+1))
  exact aux h f start step

theorem growM_not_strong : ¬ Strong growM := by
  intro h
  exact Strong.no_infinite_chain h growSeq rfl growSeq_step

theorem growM_unsafe : ¬ Safe growE :=
  fun safe => growM_not_strong (safe growM_typed)

theorem growM_no_reachable_cycle :
    ¬ ∃ n p, Steps growM n ∧ Step n p ∧ Steps p n := by
  rintro ⟨n,p,reach,step,back⟩
  exact growTree_no_cycle (.app .leaf .leaf) reach ⟨p,step,back⟩

end FrontierResearch
