import FrontierResearch.Suffix.Fixed
import FrontierResearch.Suffix.Iteration
import FrontierResearch.SNDiag.Numeral

namespace FrontierResearch.Suffix
open Counter Counter.Coding Bracket Cube SNDiag

def stride := 1 + (translate next).count

def offset (i n k : Nat) := i + (n-k) * stride

def suffix (i n k : Nat) := theory ((translate (num k)).code (offset i n k))

theorem move (i : Nat) (h : k < n) :
    offset i n (k+1) + 1 + (translate next).count = offset i n k := by
  have e : n-k = n-(k+1)+1 := by omega
  unfold offset
  rw [e,Nat.succ_mul]
  unfold stride
  omega

/-- Starting from the innermost zero, use one iteration per added successor. -/
theorem numeral {S : Type} {v : S → Regs} {i n : S → Nat}
    (hi : Can v i) (hn : Can v n) :
    Can v (fun s => theory ((translate (num (n s))).code (i s))) := by
  let a := fun s => suffix (i s) (n s)
  have z : Can v (fun s => a s 0) := by
    exact fixed (translate (num 0)) (hi.add ((minus hn (.lit 0)).mul (.lit stride)))
  have step : Can (frame (n := n) v a) (fun t => a t.val.1 (t.val.2+1)) := by
    let w := frame (n := n) v a
    let j := fun t : Stage n => offset (i t.val.1) (n t.val.1) (t.val.2+1)
    have k : Can w (fun t => t.val.2) := ⟨_,.arg 1,fun _ => rfl⟩
    have last : Can w (fun t => a t.val.1 t.val.2) := ⟨_,.arg 0,fun _ => rfl⟩
    have hj : Can w j := (outer a hi).add
      ((minus (outer a hn) (k.add (.lit 1))).mul (.lit stride))
    apply app_code (l := fun _ => translate next) (r := fun t => translate (num t.val.2))
      hj (.lit _) (fixed _ (hj.add (.lit 1)))
    apply last.ext
    intro t
    unfold j
    rw [move _ t.property]
    rfl
  apply (count_up a hn z step).ext
  intro s
  simp only [a,suffix,offset,Nat.sub_self,Nat.zero_mul,Nat.add_zero]

def header (t : Tree) := link t.count (theory (t.code 1))

def diagonal (t : Tree) := Tree.app t (translate (num (header t)))

theorem printer :
    ∃ f, Prim f ∧ ∀ t, f (input (header t)) = theory ((diagonal t).code 0) := by
  let v := fun t => input (header t)
  have n : Can v header := ⟨_,.arg 0,fun _ => rfl⟩
  have c : Can v Tree.count := Can.left (g := fun t => theory (t.code 1)) n
  have l : Can v (fun t => theory (t.code 1)) := Can.right (f := Tree.count) n
  exact app_code (l := id) (r := fun t => translate (num (header t))) (j := fun _ => 0)
    (.lit _) c l (numeral ((Can.lit 1).add c) n)

/-- Check the base list, the first successor block, and their junction. -/
theorem controls (i : Nat) :
    offset i 0 0 = i ∧ offset i 1 0 = i+stride ∧
    (translate (num 1)).code i =
      includeTy (node (i+1)) (.arr (node (i+stride)) (node i)) ::
      ((translate next).code (i+1) ++ (translate zero).code (i+stride)) ∧
    first (header Tree.K) = 1 ∧ rest (header Tree.K) = theory (Tree.K.code 1) := by
  refine ⟨by simp [offset],by simp [offset],?_,first_link _ _,rest_link _ _⟩
  have e : i+stride = i+1+(translate next).count := (Nat.add_assoc _ _ _).symm
  rw [e]
  rfl

end FrontierResearch.Suffix
