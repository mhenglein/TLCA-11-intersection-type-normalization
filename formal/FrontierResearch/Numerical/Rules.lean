import FrontierResearch.Numerical.Types
import FrontierResearch.Numerical.Horn

namespace FrontierResearch.Numerical
open Counter Counter.Coding

def okType (a : Nat) := link 1 a
def okPair (a b : Nat) := link 2 (link a b)
def okList (e : Nat) := link 3 e
def eqn (a b : Nat) := link 4 (link a b)
def typing (g m a : Nat) := link 5 (link g (link m a))
def subject (m : Nat) := link 6 m

/-- The first six cases certify canonical inputs, independently of the calculus.
Cases 6 to 11 are equality, 12 to 18 typing, and 19 forgets the context and type.
An absent entry in case 6 gives the reflexive equality at the default type. -/
def rule (e j g m u a b : Nat) :=
  if j = 0 then clause (okType (link 0 a)) 0 0 else
  if j = 1 then clause (okType (fn a b)) (okType a) (okType b) else
  if j = 2 then clause (okType (cap a b)) (okType a) (okType b) else
  if j = 3 then clause (okPair a b) (okType a) (okType b) else
  if j = 4 then clause (okList 0) 0 0 else
  if j = 5 then clause (okList (link (link a b) g)) (okPair a b) (okList g) else
  if j = 6 then clause (eqn (first (grab e g)) (rest (grab e g))) 0 0 else
  if j = 7 then clause (eqn a a) 0 0 else
  if j = 8 then clause (eqn b a) (eqn a b) 0 else
  if j = 9 then clause (eqn a b) (eqn a u) (eqn u b) else
  if j = 10 then clause (eqn (fn g a) (fn m b)) (eqn g m) (eqn a b) else
  if j = 11 then clause (eqn (cap g a) (cap m b)) (eqn g m) (eqn a b) else
  if j = 12 then clause (typing g (varCode m) (grab g m)) 0 0 else
  if j = 13 then clause (typing g (lamCode m) (fn a b)) (typing (link a g) m b) 0 else
  if j = 14 then clause (typing g (appCode m u) b) (typing g m (fn a b)) (typing g u a) else
  if j = 15 then clause (typing g m (cap a b)) (typing g m a) (typing g m b) else
  if j = 16 then clause (typing g m a) (typing g m (cap a b)) 0 else
  if j = 17 then clause (typing g m b) (typing g m (cap a b)) 0 else
  if j = 18 then clause (typing g m b) (typing g m a) (eqn a b) else
  if j = 19 then clause (subject m) (typing g m a) 0 else
  clause 0 0 0

def command (j g m u a b : Nat) := link j (link g (link m (link u (link a b))))

def operation (e i : Nat) :=
  rule e (first i) (first (rest i)) (first (rest (rest i))) (first (rest (rest (rest i))))
    (first (rest (rest (rest (rest i))))) (rest (rest (rest (rest (rest i)))))

theorem command_eq (e j g m u a b : Nat) :
    operation e (command j g m u a b) = rule e j g m u a b := by
  simp only [operation,command,first_link,rest_link]

section
attribute [local irreducible] link first rest grab

theorem rule_prim {e j g m u a b : Regs → Nat}
    (he : Prim e) (hj : Prim j) (hg : Prim g) (hm : Prim m)
    (hu : Prim u) (ha : Prim a) (hb : Prim b) :
    Prim (fun s => rule (e s) (j s) (g s) (m s) (u s) (a s) (b s)) := by
  have q := grab_prim he hg
  have r := grab_prim hg hm
  unfold rule clause okType okPair okList eqn typing subject fn cap varCode lamCode appCode
  iterate 20 (focus refine hj.eq (.lit _) ?_ ?_; rotate_left 1)
  all_goals repeat' first | apply Prim.pair | assumption | exact q.fst | exact q.snd | apply Prim.lit

end

theorem certified : Certified operation := by
  intro e i a b
  exact rule_prim a b.fst b.snd.fst b.snd.snd.fst b.snd.snd.snd.fst
    b.snd.snd.snd.snd.fst b.snd.snd.snd.snd.snd

theorem fire (j g m u a b : Nat) (h : rule e j g m u a b = clause r p q)
    (x : Proved operation e p) (y : Proved operation e q) : Proved operation e r :=
  .step (command j g m u a b) ((command_eq _ _ _ _ _ _ _).trans h) x y

end FrontierResearch.Numerical
