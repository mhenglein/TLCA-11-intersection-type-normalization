import FrontierResearch.Sound

/-! A finite syntactic certificate. Start with any family of expressions.
Split each variable into a positive and a negative copy. Optionally conjoin
the original, unsplit expression to the positive equation. -/
namespace FrontierResearch

def Sub (a b : Candidate) : Prop := ∀ ⦃m⦄, a.holds m → b.holds m

theorem Sub.antisymm {a b : Candidate} (l : Sub a b) (r : Sub b a) : a = b := by
  have h : a.holds = b.holds := funext fun _ => propext ⟨fun h => l h, fun h => r h⟩
  cases a; cases b
  cases h
  rfl

theorem arrow_mono (domain : Sub c a) (range : Sub b d) :
    Sub (arrow a b) (arrow c d) :=
  fun _ h => ⟨h.1, fun r u hu => range (h.2 r u (domain hu))⟩

/-- Include the top candidate to make the empty intersection well defined. -/
def glb (P : Candidate → Prop) : Candidate :=
  intersect (α := {x : Candidate // P x ∨ x = base}) ⟨base, .inr rfl⟩ Subtype.val

theorem glb_le (P : Candidate → Prop) {a} (ha : P a) : Sub (glb P) a :=
  fun _ h => h ⟨a, .inl ha⟩

theorem le_glb (P : Candidate → Prop) {a} (h : ∀ b, P b → Sub a b) : Sub a (glb P) := by
  intro m hm x
  rcases x with ⟨b, hb | rfl⟩
  · exact h b hb hm
  · exact a.strong hm

def lub (P : Candidate → Prop) : Candidate := glb (fun b => ∀ a, P a → Sub a b)

theorem le_lub (P : Candidate → Prop) {a} (ha : P a) : Sub a (lub P) :=
  le_glb _ (fun _ h => h a ha)

theorem lub_le (P : Candidate → Prop) {a} (h : ∀ b, P b → Sub b a) : Sub (lub P) a :=
  glb_le _ h

namespace Signed
abbrev Pair := Candidate × Candidate
def Below (p q : Pair) := Sub p.1 q.1 ∧ Sub q.2 p.2
def swap (p : Pair) : Pair := (p.2, p.1)

abbrev Vector := Nat → Pair

def pos (i : Nat) := Ty.atom (2*i)
def neg (i : Nat) := Ty.atom (2*i+1)

def label (s : Bool) : Ty → Ty
  | .atom i => if s then pos i else neg i
  | .arr a b => .arr (label (!s) a) (label s b)
  | .meet a b => .meet (label s a) (label s b)

def plain : Ty → Ty
  | .atom i => pos i
  | .arr a b => .arr (plain a) (plain b)
  | .meet a b => .meet (plain a) (plain b)

def read (p : Vector) (n : Nat) : Candidate :=
  if n % 2 = 0 then (p (n/2)).1 else (p (n/2)).2

@[simp] theorem read_pos (p i) : denote (read p) (pos i) = (p i).1 := by
  simp only [pos,denote,read,if_pos (show 2*i % 2 = 0 by omega),show 2*i/2 = i by omega]

@[simp] theorem read_neg (p i) : denote (read p) (neg i) = (p i).2 := by
  simp only [neg,denote,read,if_neg (show ¬ (2*i+1) % 2 = 0 by omega),
    show (2*i+1)/2 = i by omega]

def sides (t : Ty) (p : Vector) : Pair :=
  (denote (read p) (label true t), denote (read p) (label false t))

theorem cap_mono (h : Sub a b) (k : Sub c d) : Sub (cap a c) (cap b d) :=
  fun _ t => ⟨h t.1,k t.2⟩

def Le (p q : Vector) := ∀ i, Below (p i) (q i)

theorem sides_mono (t : Ty) (h : Le p q) : Below (sides t p) (sides t q) := by
  induction t with
  | atom i => simpa [sides,label] using h i
  | arr _ _ ih ik => exact ⟨arrow_mono ih.2 ik.1,arrow_mono ih.1 ik.2⟩
  | meet _ _ ih ik => exact ⟨cap_mono ih.1 ik.1,cap_mono ih.2 ik.2⟩

def rev (p : Vector) : Vector := fun i => swap (p i)

theorem sides_rev (t : Ty) (p : Vector) : sides t (rev p) = swap (sides t p) := by
  induction t with
  | atom i => simp [sides,label,rev,swap]
  | arr a b ih ik | meet a b ih ik =>
    simp only [sides,swap,Prod.mk.injEq] at ih ik
    simp only [sides,swap,label,denote,Bool.not_true,Bool.not_false,ih.1,ih.2,ik.1,ik.2]

def op (T : Nat → Ty) (p : Vector) : Vector := fun i => sides (T i) p

def Prefix (T : Nat → Ty) (p : Vector) := Le (op T p) p
def leastVec (T : Nat → Ty) : Vector := fun i =>
  (glb (fun a => ∃ p, Prefix T p ∧ a = (p i).1),
   lub (fun b => ∃ p, Prefix T p ∧ b = (p i).2))

theorem below_pre (h : Prefix T p) : Le (leastVec T) p :=
  fun _ => ⟨glb_le _ ⟨p,h,rfl⟩,le_lub _ ⟨p,h,rfl⟩⟩

theorem greatest_lower (h : ∀ q, Prefix T q → Le p q) : Le p (leastVec T) :=
  fun i => ⟨le_glb _ (fun _ ⟨q,hq,e⟩ => e.symm ▸ (h q hq i).1),
            lub_le _ (fun _ ⟨q,hq,e⟩ => e.symm ▸ (h q hq i).2)⟩

theorem fixedVec (T) : op T (leastVec T) = leastVec T := by
  have down : Prefix T (leastVec T) := by
    apply greatest_lower
    intro p hp i
    have step := sides_mono (T i) (below_pre hp)
    exact ⟨fun _ x => (hp i).1 (step.1 x), fun _ x => step.2 ((hp i).2 x)⟩
  have up := below_pre (T := T) (p := op T (leastVec T))
    (fun i => sides_mono (T i) down)
  funext i
  exact Prod.ext ((down i).1.antisymm (up i).1) ((up i).2.antisymm (down i).2)

theorem nestedVec (T i) : Sub (leastVec T i).1 (leastVec T i).2 := by
  have h : Prefix T (rev (leastVec T)) := by
    intro j
    change Below (sides (T j) (rev _)) (swap (leastVec T j))
    rw [sides_rev, show sides (T j) (leastVec T) = leastVec T j from congrFun (fixedVec T) j]
    exact ⟨fun _ t => t,fun _ t => t⟩
  exact (below_pre h i).1

/-- The unsplit expression lies between the two signed versions. -/
theorem sandwich (t : Ty) (h : ∀ i, Sub (p i).1 (p i).2) :
    Sub (sides t p).1 (denote (read p) (plain t)) ∧
    Sub (denote (read p) (plain t)) (sides t p).2 := by
  induction t with
  | atom i =>
    simp only [sides,label,plain,read_pos,read_neg,if_true,Bool.false_eq_true,if_false]
    exact ⟨fun _ x => x,h i⟩
  | arr _ _ ih ik => exact ⟨arrow_mono ih.2 ik.1,arrow_mono ih.1 ik.2⟩
  | meet _ _ ih ik => exact ⟨cap_mono ih.1 ik.1,cap_mono ih.2 ik.2⟩

/-- Entry i gives the expression for pair i and a switch for the extra conjunct. -/
abbrev Spec := List (Ty × Bool)
def entry (xs : Spec) (i : Nat) := xs[i]?.getD (.atom i,false)
def laws (xs : Spec) (i : Nat) : Theory :=
  let t := (entry xs i).1
  [(pos i, if (entry xs i).2 then .meet (label true t) (plain t) else label true t),
   (neg i, label false t)]
def generate (xs : Spec) : Theory := (List.range xs.length).flatMap (laws xs)

def solution (xs : Spec) := read (leastVec (fun i => (entry xs i).1))

theorem signed_model (xs : Spec) : Models (generate xs) (solution xs) := by
  let T := fun i => (entry xs i).1
  let p := leastVec T
  change Models (generate xs) (read p)
  intro a b hab
  obtain ⟨i,_,eq⟩ := List.mem_flatMap.mp hab
  have hi : sides (T i) p = p i := congrFun (fixedVec T) i
  have extra := (sandwich (T i) (nestedVec T)).1
  change Sub (sides (T i) p).1 (denote (read p) (plain (T i))) at extra
  rw [hi] at extra
  have h₁ : denote (read p) (label true (T i)) = (p i).1 := congrArg Prod.fst hi
  have h₂ : denote (read p) (label false (T i)) = (p i).2 := congrArg Prod.snd hi
  simp only [laws, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [read_pos]
    split
    · change (p i).1 = cap (denote (read p) (label true (T i))) (denote (read p) (plain (T i)))
      rw [h₁]
      exact Sub.antisymm (fun _ t => ⟨t,extra t⟩) (fun _ t => t.1)
    · exact h₁.symm
  · rw [read_neg]; exact h₂.symm

theorem signed_safe (xs : Spec) : Safe (generate xs) := (signed_model xs).safe

end Signed
end FrontierResearch
