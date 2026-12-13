import FrontierResearch.Cube.Ordinary
import FrontierResearch.Complete

namespace FrontierResearch.Cube

/-- Only fixed ground inclusions, encoded with the original equality rule. -/
def includeTy (x y : Ty) := (x,Ty.meet x y)

inductive Tree where
  | S | K | app (f u : Tree)
  deriving DecidableEq, Repr

def Tree.term : Tree → Term
  | .S => sTerm
  | .K => kTerm
  | .app f u => .app f.term u.term

def Tree.count : Tree → Nat
  | .S | .K => 1
  | .app f u => 1 + f.count + u.count

theorem Tree.pos (t : Tree) : 0 < t.count := by cases t <;> simp [count] <;> omega

/-- Preorder numbering. Slot j uses 16j+1 through 16j+8 for the
two copies of S (the first four for K) and 16j+15 for its node. -/
def node (j : Nat) := Ty.atom (16*j+15)
def Tree.code : Tree → Nat → Theory
  | .S, i => [includeTy (sPrint (8*i)) (node i)]
  | .K, i => [includeTy (kPrint (8*i)) (node i)]
  | .app f u, i =>
    let j := i+1
    let k := j+f.count
    includeTy (node j) (.arr (node k) (node i)) :: (f.code j ++ u.code k)

theorem s_typing : Has E g sTerm (sTy a b c d) := by
  let k := push (.meet a d) (push (.arr d b) (push (.arr a (.arr b c)) g))
  have f : Has E k (.var 2) (.arr a (.arr b c)) := .var _ _
  have r : Has E k (.var 1) (.arr d b) := .var _ _
  have x : Has E k (.var 0) (.meet a d) := .var _ _
  exact .lam (.lam (.lam (.app (.app f (.left x)) (.app r (.right x)))))

theorem k_typing : Has E g kTerm (kTy a b) :=
  .lam (.lam (.var (push b (push a g)) 1))

theorem use (h : includeTy a b ∈ E) (p : Has E g m a) : Has E g m b :=
  .right (.conv p (.given h))

theorem Tree.typed_in (t : Tree) (i : Nat) (g : Ctx) (sub : ∀ e ∈ t.code i, e ∈ E) :
    Has E g t.term (node i) := by
  induction t generalizing i with
  | S => exact use (a := sPrint (8*i)) (sub _ List.mem_cons_self) (.pair s_typing s_typing)
  | K => exact use (a := kPrint (8*i)) (sub _ List.mem_cons_self) (.pair k_typing k_typing)
  | app f u l r =>
    have hf := l (i+1) (fun _ p => sub _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl p))))
    have hu := r (i+1+f.count)
      (fun _ p => sub _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr p))))
    exact .app (use (sub _ List.mem_cons_self) hf) hu

theorem Tree.typed (t : Tree) (i : Nat) (g : Ctx) : Has (t.code i) g t.term (node i) :=
  t.typed_in i g (fun _ p => p)

def assign (v : Nat → Ty) (x : Nat) :=
  if x % 16 = 15 then v (x / 16) else Ty.atom x

@[simp] theorem tr_node (v : Nat → Ty) (i : Nat) : tr (assign v) (node i) = v i := by
  simp only [node,tr,assign]
  rw [if_pos (by omega),show (16*i+15)/16 = i by omega]

theorem tr_mark (v : Nat → Ty) {j i : Nat} (l : 8*i ≤ j) (h : j < 8*i+4) (b : Bool) :
    tr (assign v) (mark j b) = mark j b := by
  simp only [mark,tr,assign]
  have d : b.toNat ≤ 1 := by cases b <;> decide
  rw [if_neg (by omega)]

@[simp] theorem tr_sPrint (v : Nat → Ty) (i : Nat) :
    tr (assign v) (sPrint (8*i)) = sPrint (8*i) := by
  simp only [sPrint,copies,sCase,sTy,tr]
  repeat first | rw [tr_mark v (i := i) (by omega) (by omega)]

@[simp] theorem tr_kPrint (v : Nat → Ty) (i : Nat) :
    tr (assign v) (kPrint (8*i)) = kPrint (8*i) := by
  simp only [kPrint,copies,kCase,kTy,tr]
  repeat first | rw [tr_mark v (i := i) (by omega) (by omega)]

end FrontierResearch.Cube
