import OneRedex.Terms

namespace FrontierResearch.Effective

def root : Term → Term → List Term
  | .lam b, u => [inst b u]
  | _, _ => []

/-- One entry per redex position. Distinct positions can give the same result. -/
def next : Term → List Term
  | .var _ => []
  | .lam b => (next b).map Term.lam
  | .app f u => root f u ++ (next f).map (fun g => .app g u) ++
      (next u).map (Term.app f)

theorem mem_next : n ∈ next m ↔ Step m n := by
  constructor
  · induction m generalizing n with
    | var => simp [next]
    | lam b ih =>
      intro h
      obtain ⟨_,k,rfl⟩ := List.mem_map.mp h
      exact .lam (ih k)
    | app f u ih ik =>
      simp only [next, List.mem_append, List.mem_map]
      rintro ((h | ⟨_,k,rfl⟩) | ⟨_,k,rfl⟩)
      · cases f <;> simp [root] at h
        subst n
        exact .beta _ _
      · exact .left (ih k)
      · exact .right (ik k)
  · intro s
    induction s with
    | beta => simp [next,root]
    | lam _ ih => exact List.mem_map_of_mem ih
    | left _ ih => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ih))
    | right _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

/-- No reduction of length k starts here. A normal form first passes at 1. -/
def stops : Nat → Term → Bool
  | 0, _ => false
  | k+1, m => (next m).all (stops k)

theorem stops_succ : stops (k+1) m = true ↔ ∀ n, Step m n → stops k n = true := by
  simp only [stops,List.all_eq_true,mem_next]

theorem raise (h : stops k m = true) (le : k ≤ j) : stops j m = true := by
  induction k generalizing m j with
  | zero => contradiction
  | succ k ih =>
    cases j with
    | zero => contradiction
    | succ j => exact stops_succ.mpr fun n s => ih (stops_succ.mp h n s) (Nat.le_of_succ_le_succ le)

/-- Combine bounds for finitely many children without a choice function. -/
theorem common (xs : List Term) (h : ∀ n ∈ xs, ∃ k, stops k n = true) :
    ∃ k, ∀ n ∈ xs, stops k n = true := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := h x (by simp)
    obtain ⟨b,hb⟩ := ih fun n hn => h n (by simp [hn])
    refine ⟨max a b, fun n hn => ?_⟩
    rcases List.mem_cons.mp hn with rfl | hn
    · exact raise ha (Nat.le_max_left _ _)
    · exact raise (hb n hn) (Nat.le_max_right _ _)

theorem strong_iff : Strong m ↔ ∃ k, stops k m = true := by
  constructor
  · intro h
    induction h with
    | intro m _ ih =>
      obtain ⟨k,hk⟩ := common (next m) fun n hn => ih n (mem_next.mp hn)
      exact ⟨k+1,stops_succ.mpr fun n s => hk n (mem_next.mpr s)⟩
  · rintro ⟨k,h⟩
    induction k generalizing m with
    | zero => contradiction
    | succ k ih => exact .intro m fun n s => ih (stops_succ.mp h n s)

end FrontierResearch.Effective
