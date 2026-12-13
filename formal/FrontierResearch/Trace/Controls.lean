import FrontierResearch.Trace.Run

namespace FrontierResearch.Trace

/-- The inner binder supplies role 2 for the transition. Two tests on the outer
binder must share the same grow, move and stop instructions. -/
def exampleTable : Instance where
  slots := [.grow ((((2,1),[]),0),[]), .move ((2,3,1),[]), .stop (3,[])]
  goal := ((0,0),[(1,0)])

def exampleCode := Code.grow 1 (.move 3 0 (.stop 4))

theorem example_accepts : Accepts exampleTable := by
  refine ⟨exampleCode,fun p hp => ?_⟩
  have h : p.2 = 0 := by
    simp only [exampleTable,entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  rw [h]
  apply Checks.grow (ds := ((2,1),[])) rfl List.mem_cons_self
  intro q hq
  simp only [entries,List.mem_singleton] at hq
  subst q
  exact .move rfl rfl List.mem_cons_self (.stop rfl List.mem_cons_self)

theorem example_failure : ¬ Safe (equations exampleTable) := accepted_unsafe example_accepts

/-- Separate witnesses for two labels do not suffice. -/
def splitTable : Instance where
  slots := [.stop (0,[]), .stop (1,[])]
  goal := ((0,0),[(0,1)])

private theorem split_stop (v : Checks (.mark 0 :: splitTable.slots) c a) :
    (c = .stop 1 ∧ a = 0) ∨ (c = .stop 2 ∧ a = 1) := by
  cases v with
  | @stop _ i _ _ h k =>
    match i with
    | 0 => cases h
    | 1 | 2 => cases h; simp [entries] at k; subst a; simp
    | i+3 => simp [splitTable] at h
  | move h _ _ _ | grow h _ _ =>
    have bad := List.mem_of_getElem? h
    simp [splitTable] at bad

theorem split_control :
    Checks (.mark 0 :: splitTable.slots) (.stop 1) 0 ∧
    Checks (.mark 0 :: splitTable.slots) (.stop 2) 1 ∧ ¬ Accepts splitTable := by
  refine ⟨.stop rfl List.mem_cons_self,.stop rfl List.mem_cons_self,?_⟩
  rintro ⟨c,h⟩
  have x := split_stop (c := c) (a := 0) (h (0,0) List.mem_cons_self)
  have y := split_stop (c := c) (a := 1) (h (0,1) (by simp [entries,splitTable]))
  simp at x y
  cases x.symm.trans y

end FrontierResearch.Trace
