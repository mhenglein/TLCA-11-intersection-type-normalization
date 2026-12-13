import FrontierResearch.SProbe.Target

/-! The three equations for the application S S. -/

namespace FrontierResearch.SProbe
open Marker Uniform Guarded

def copyAt (i : Nat) := shape (.atom i) (.atom (i+1)) (.atom (i+2)) (.atom (i+3))
def pairAt (i : Nat) := Ty.meet (copyAt i) (copyAt (i+4))
def L := Ty.atom 16
def R := Ty.atom 17
def O := Ty.atom 18
def tree : Theory := [incl (pairAt 0) L, incl (pairAt 8) R, incl L (.arr R O)]

theorem tree_typed : Has tree g (.app S S) O := by
  have l : Has tree g S L :=
    useIncl (a := pairAt 0) List.mem_cons_self (.pair S_typed S_typed)
  have r : Has tree g S R :=
    useIncl (a := pairAt 8) (by simp [tree]) (.pair S_typed S_typed)
  exact .app (useIncl (a := L) (by simp [tree]) l) r

theorem of_inclusion {v : Nat → Pred} (ok : Valid E v)
    (mem : incl x y ∈ E) (h : Sem v x w m) : Sem v y w m := by
  have e : Sem v x = Sem v (.meet x y) := ok mem
  rw [e] at h
  exact h.2

/-- Even the right leaf tests can be changed. Four of the left input
sorts already rule out this class of interpretations. -/
theorem excluded {v : Nat → Pred} (st : ∀ i, Stable (v i))
    (a : Free (v 0)) (b : Free (v 1)) (a' : Free (v 4)) (b' : Free (v 5)) :
    ¬ Valid tree v := by
  intro ok
  have sn : Strong (.lam d) :=
    empty_safe (show Has [] Copy.plain (.lam d) (.arr B Copy.P) from .lam Copy.self_typing)
  have l : Sem v L Name.plain (G (.lam d)) := by
    apply of_inclusion ok (x := pairAt 0) List.mem_cons_self
    exact ⟨G_passes (st 0) (st 1) (st 2) (st 3) a b (fun _ => rfl) sn,
      G_passes (st 4) (st 5) (st 6) (st 7) a' b' (fun _ => rfl) sn⟩
  have r : Sem v R Name.plain S := by
    apply of_inclusion ok (x := pairAt 8) (by simp [tree])
    exact ⟨S_passes (st 8) (st 9) (st 10) (st 11), S_passes (st 12) (st 13) (st 14) (st 15)⟩
  have f : Sem v (.arr R O) Name.plain (G (.lam d)) :=
    of_inclusion ok (by simp [tree]) l
  have t : Sem v O Name.plain (.app (G (.lam d)) S) := Arrow.apply f r
  exact tree_failure ((st 18).clean t Term.var (fun i => variable_inert i))

/-- Split the right leaf's type at its first two arrows. -/
def first := Ty.arr B (.arr B B)
def second := Ty.arr B B
def third := Ty.arr (.meet B B) B
def rest := Ty.arr (.arr B second) (.arr (.meet first B) third)

theorem ordinary : Has [] g (.app S S) rest :=
  .app (S_typed (a := first) (b := second) (c := third) (e := B))
    (S_typed (a := B) (b := B) (c := B) (e := B))

/-- Use that very same decomposition to interpret both copies. -/
def value (i : Nat) : Candidate :=
  let v := fun _ => base
  match i with
  | 0 | 4 => denote v first
  | 1 | 5 => denote v second
  | 2 | 6 => denote v third
  | 16 => denote v (shape first second third B)
  | 17 => denote v (shape B B B B)
  | 18 => denote v rest
  | _ => base

theorem idem (p : Candidate) : cap p p = p := by
  have eq : (cap p p).holds = p.holds := by
    funext m
    exact propext ⟨And.left,fun h => ⟨h,h⟩⟩
  have ext : ∀ c d : Candidate, c.holds = d.holds → c = d := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h
    cases h
    rfl
  exact ext _ _ eq

theorem solved : Models tree value := by
  intro x y h
  simp only [tree,incl,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change cap (value 16) (value 16) = cap (cap (value 16) (value 16)) (value 16)
    rw [idem,idem]
  · change cap (value 17) (value 17) = cap (cap (value 17) (value 17)) (value 17)
    rw [idem,idem]
  · exact (idem (value 16)).symm

theorem separation :
    Has [] Copy.plain (.app S S) rest ∧ Has tree Copy.plain (.app S S) O ∧
    Strong (.app S S) ∧ FiniteSafe tree ∧
    (∀ v : Nat → Pred, (∀ i, Stable (v i)) →
      Free (v 0) → Free (v 1) → Free (v 4) → Free (v 5) → ¬ Valid tree v) :=
  ⟨ordinary,tree_typed,empty_safe (ordinary (g := Copy.plain)),(finite_iff _).mpr solved.safe,
    fun _ st => excluded st⟩

end FrontierResearch.SProbe
