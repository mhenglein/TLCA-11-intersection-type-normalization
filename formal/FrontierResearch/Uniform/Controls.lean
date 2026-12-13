import FrontierResearch.Uniform.Tests
import FrontierResearch.Copy.Identity

namespace FrontierResearch.Uniform
open Copy

/-- The same requested types in the positive and negative controls. -/
def examples (i j : Nat) : Theory := [rule i j P,rule i j (idTy P)]

theorem examples_safe (ne : i ≠ j) : FiniteSafe (examples i j) := by
  apply safe
  intro e he
  simp only [examples,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact ⟨i,j,P,ne,rfl⟩
  · exact ⟨i,j,idTy P,ne,rfl⟩

/-- A rule mentioning its own source permits self-application. -/
theorem self_control (ne : i ≠ j) :
    let u := both i j
    let E := [rule i j u,rule j i (.arr u (.atom j))]
    FiniteSafe E ∧ Has E plain d (.arr u u) ∧ Has E plain (.app d ident) u := by
  intro u E
  have x : Has E (push u plain) (.var 0) u := .var _ _
  have f : Has E (push u plain) (.var 0) (.arr u u) :=
    Guarded.useIncl (a := u) List.mem_cons_self x
  have t : Has E plain d (.arr u u) := .lam (.app f x)
  refine ⟨safe ?_,t,.app t (.pair id_typing id_typing)⟩
  intro e he
  simp only [E,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact ⟨i,j,u,ne,rfl⟩
  · exact ⟨j,i,_,Ne.symm ne,rfl⟩

def answer := Ty.arr (.arr P (.arr P C)) C

theorem function_type (i j : Nat) : Has (examples i j) g F (.arr (both i j) answer) := by
  let k := push (.arr P (.arr P C)) (push (both i j) g)
  have z : Has (examples i j) k (.var 1) (both i j) := .var _ _
  have h : Has (examples i j) k (.var 0) (.arr P (.arr P C)) := .var _ _
  have l : Has (examples i j) k (.var 1) (idTy P) :=
    Guarded.useIncl (a := both i j) List.mem_cons_self z
  have r : Has (examples i j) k (.var 1) (idTy (idTy P)) :=
    Guarded.useIncl (a := both i j) (by simp [examples,rule,idTy]) z
  exact .lam (.lam (.app (.app h (.app l self_typing))
    (.app (.app r id_typing) self_typing)))

theorem alias_type (i : Nat) : Has (examples i i) g fake (both i i) := by
  let x := Ty.atom i
  have k : Has (examples i i) (push x g) (.lam (.var 1)) (idTy x) :=
    .lam (.var (push x (push x g)) 1)
  have erase : Has (examples i i) (push x g) (.lam (.var 1)) (.arr answer x) :=
    .lam (.var (push answer (push x g)) 1)
  have j : Has (examples i i) g fake (idTy x) :=
    .lam (.app erase (.app (function_type i i) (.pair k k)))
  exact .pair j j

theorem alias_cycle (i : Nat) : ReachesCycle (examples i i) := by
  let t := Term.lam (.app (.app (.var 0) (.app (.lam d) inside)) (.app (.app fake ident) d))
  refine ⟨plain,.app F fake,answer,t,t,.app (function_type i i) (alias_type i),?_,?_,.refl _⟩
  · exact .cons (.beta _ _)
      (.cons (.lam (.left (.right (.beta _ _))))
      (.cons (.lam (.left (.right (.right (.beta _ _)))))
      (.cons (.lam (.left (.right (.right (.lam (.right (.left (.beta _ _)))))))) (.refl _))))
  · exact .lam (.left (.right (.right (.lam (.right loop)))))

theorem exact_pair : FiniteSafe (examples i j) ↔ i ≠ j := by
  refine ⟨fun h eq => ?_,examples_safe⟩
  subst j
  exact reaches_cycle_unsafe (alias_cycle i) ((finite_iff _).mp h)

end FrontierResearch.Uniform
