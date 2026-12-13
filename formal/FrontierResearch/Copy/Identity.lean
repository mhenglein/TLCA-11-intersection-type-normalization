import FrontierResearch.Guarded.Theory

/-! One identity type admits a loop in a discarded term. Two independent
identity types suffice for safety of this entire second theory. -/
namespace FrontierResearch.Copy
open Guarded

def selfTy (x y : Ty) := Ty.arr (.meet x (.arr x y)) y
def idTy (x : Ty) := Ty.arr x x

def P := selfTy (.atom 0) (.atom 1)
def Q := selfTy (.atom 2) (.atom 3)
def V := Ty.atom 4
def A := Ty.atom 5
def B := Ty.atom 6
def C := Ty.atom 7
def a := Ty.atom 8
def b := Ty.atom 9
def out := Ty.atom 10

def demands := Ty.meet (.arr P A) (.arr (idTy V) (.arr Q B))
def result := Ty.arr (.arr A (.arr B C)) C
def T := Ty.arr demands result
def test (u : Ty) : Theory := [incl T (.arr u out)]
def singleTest := test (idTy a)
def doubleTest := test (.meet (idTy a) (idTy b))

/-- F = λi h.h (i δ) ((i I) δ). -/
def F : Term :=
  .lam (.lam (.app (.app (.var 0) (.app (.var 1) d))
    (.app (.app (.var 1) ident) d)))

theorem self_typing : Has E g d (selfTy x y) := by
  have t : Has E (push (.meet x (.arr x y)) g) (.var 0) (.meet x (.arr x y)) :=
    .var _ _
  exact .lam (.app (.right t) (.left t))

theorem id_typing : Has E g ident (idTy x) :=
  .lam (.var (push x g) 0)

theorem source : Has E g F T := by
  let k := push (.arr A (.arr B C)) (push demands g)
  have i : Has E k (.var 1) demands := .var _ _
  have h : Has E k (.var 0) (.arr A (.arr B C)) := .var _ _
  exact .lam (.lam (.app (.app h (.app (.left i) self_typing))
    (.app (.app (.right i) id_typing) self_typing)))

theorem run (h : Has (test u) g m u) : Has (test u) g (.app F m) out :=
  .app (useIncl (a := T) List.mem_cons_self source) h

def plain : Ctx := fun _ => C

/-- J = λx.(λw.x)(F (λy.x)). -/
def fake : Term := .lam (.app (.lam (.var 1)) (.app F (.lam (.var 1))))

theorem fake_type : Has singleTest g fake (idTy a) := by
  have k : Has singleTest (push a g) (.lam (.var 1)) (idTy a) :=
    .lam (.var (push a (push a g)) 1)
  have erase : Has singleTest (push a g) (.lam (.var 1)) (.arr out a) :=
    .lam (.var (push out (push a g)) 1)
  exact .lam (.app erase (run k))

def applied (m : Term) :=
  Term.lam (.app (.app (.var 0) (.app m d)) (.app (.app m ident) d))
def constD := Term.lam d
def discarded := Term.app (.lam d) (.app F constD)
def inside := Term.lam (.app (.app (.var 0) (.app constD d)) omegaTerm)

theorem cycle : ReachesCycle singleTest := by
  have p : Steps (.app F fake) (applied fake) := .cons (.beta _ _) (.refl _)
  have q : Steps (.app fake d) discarded := .cons (.beta _ _) (.refl _)
  have s : Steps (.app F constD) inside :=
    .cons (.beta _ _) (.cons (.lam (.right (.left (.beta _ _)))) (.refl _))
  have t : Steps (.app fake d) (.app (.lam d) inside) :=
    q.trans ((Steps.refl _).under_app s)
  have left := ((Steps.refl (.var 0)).under_app t).under_app
    (.refl (.app (.app fake ident) d))
  exact ⟨plain,_,out,_,_,run fake_type,p.trans left.under_lam,
    .lam (.left (.right (.right (.lam (.right loop))))),.refl _⟩

/-- Giving both sides the same denotation validates a fixed inclusion. -/
theorem matched {x y : Ty} (v : Nat → Candidate) (same : denote v x = denote v y) :
    FiniteSafe [incl x y] := by
  apply (finite_iff _).mpr
  apply Models.safe (v := v)
  intro t u member
  obtain ⟨rfl,rfl⟩ : t = x ∧ u = .meet x y := by
    simpa only [incl,List.mem_singleton,Prod.mk.injEq] using member
  rw [denote,← same]
  generalize denote v t = c
  have e : c.holds = (cap c c).holds := by
    funext m
    exact propext ⟨fun h => ⟨h,h⟩,fun h => h.1⟩
  have ext : ∀ c d : Candidate, c.holds = d.holds → c = d := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h
    cases h
    rfl
  exact ext _ _ e

def val : Nat → Candidate :=
  let p := arrow (cap base (arrow base base)) base
  fun i => match i with
  | 4 | 5 | 6 | 8 => p
  | 9 => arrow p p
  | 10 => arrow (arrow p (arrow p base)) base
  | _ => base

theorem safe : FiniteSafe doubleTest :=
  matched (x := T) (y := .arr (.meet (idTy a) (idTy b)) out) val rfl

theorem separation :
    Has singleTest plain (.app F ident) out ∧
    Has doubleTest plain (.app F ident) out ∧
    Strong (.app F ident) ∧ ¬ FiniteSafe singleTest ∧ FiniteSafe doubleTest := by
  have h : Has doubleTest plain (.app F ident) out := run (.pair id_typing id_typing)
  exact ⟨run id_typing,h,(finite_iff _).mp safe h,
    fun sn => reaches_cycle_unsafe cycle ((finite_iff _).mp sn),safe⟩

end FrontierResearch.Copy
