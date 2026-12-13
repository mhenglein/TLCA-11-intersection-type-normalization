import FrontierResearch.Bracket.Transfer
import FrontierResearch.Suffix.Code
import FrontierResearch.SNDiag.Accept

namespace FrontierResearch.SNDiag
open Counter Counter.Coding Bracket Cube

/-- Only the numeral subtree varies with the input. -/
def family (m : Term) (n : Nat) := (translate (.app m (num n))).code 0

theorem family_code (m : Term) :
    ∃ f, Prim f ∧ ∀ n, f (input n) = theory (family m n) := by
  have hn : Can input id := ⟨_,.arg 0,fun _ => rfl⟩
  exact Suffix.app_code (l := fun _ => translate m) (r := fun n => translate (num n))
    (j := fun _ => 0) (.lit _) (.lit _) (.lit _) (Suffix.numeral (.lit _) hn)

theorem family_safe (hm : width m = 0) (n : Nat) :
    FiniteSafe (family m n) ↔ Strong (.app m (num n)) :=
  reduction (m := .app m (num n)) (by rw [width,hm,num_closed]; rfl) 0

def Simulates (Q : Program) (m : Term) :=
  width m = 0 ∧ ∀ n, Strong (.app m (num n)) ↔ Accept Q n

theorem of_test (h : ∃ f, Prim f ∧ ∀ n, Accept Q n ↔ ∃ k, succeeds f n k) :
    ∃ m, Simulates Q m := by
  obtain ⟨_,p,e⟩ := h
  obtain ⟨b,hb⟩ := represent p
  exact ⟨entry b,entry_closed b,fun n => (search_iff hb n).trans (e n).symm⟩

theorem exact_family (h : Simulates Q m) (n : Nat) :
    FiniteSafe (family m n) ↔ Accept Q n :=
  (family_safe h.1 n).trans (h.2 n)

theorem junction (m : Term) :
    family m (Suffix.header (translate m)) = (Suffix.diagonal (translate m)).code 0 :=
  rfl

end FrontierResearch.SNDiag
