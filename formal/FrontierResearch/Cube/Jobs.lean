import FrontierResearch.Cube.Copies
import FrontierResearch.Cube.Sound

namespace FrontierResearch.Cube

/-- Forget ordinary atom names, keeping the arrow and meet structure. -/
def paint := tr (fun _ => .atom 0)

theorem painted (a : Ty) (k : Nat) : ht k (paint a) = ht 0 (paint a) := by
  unfold paint
  induction a with
  | atom => rfl
  | arr _ _ l r | meet _ _ l r => simp only [tr,ht,l,r]

/-- Each job assigns types to the finitely many roles at one leaf.
The bound prevents a circular definition of the candidate for a letter. -/
structure Job where
  value : Nat → Ty
  bound : Nat
  small : ∀ n i, ht n (value i) ≤ bound

def tick (L : Schedule) (j : Job) := ∀ d, ∃ n, d ≤ n ∧ L.value n = j.value
def Enough (js : List Job) (L : Schedule) := ∀ j ∈ js, tick L j

def emptyJob : Job := ⟨fun _ => .atom 0,0,fun _ _ => Nat.le_refl _⟩

theorem schedule_exists (js : List Job) : ∃ L, Enough js L := by
  let xs := emptyJob :: js
  have pos : 0 < xs.length := by simp [xs]
  let h := (xs.map Job.bound).foldr max 0
  have ub : ∀ l : List Job, ∀ j ∈ l, j.bound ≤ (l.map Job.bound).foldr max 0 := by
    intro l
    induction l with
    | nil => intro j p; cases p
    | cons k l ih =>
      intro j p
      rcases List.mem_cons.mp p with e|e
      · subst j; exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih _ e) (Nat.le_max_right _ _)
  let atTime := fun n => xs[n % xs.length]'(Nat.mod_lt _ pos)
  have small (n i : Nat) : ht (h+1) ((atTime n).value i) < h+1 := by
    have mem : atTime n ∈ xs := List.getElem_mem _
    exact Nat.lt_succ_of_le (Nat.le_trans ((atTime n).small _ _) (ub _ _ mem))
  refine ⟨⟨h+1,fun n => (atTime n).value,small⟩,?_⟩
  intro j p d
  obtain ⟨i,k,e⟩ := List.mem_iff_getElem.mp (show j ∈ xs from List.mem_cons_of_mem _ p)
  refine ⟨i + xs.length*d,?_,?_⟩
  · exact Nat.le_trans (Nat.le_mul_of_pos_left _ pos) (Nat.le_add_left _ _)
  · change (atTime _).value = _
    unfold atTime
    have eq : (i + xs.length*d) % xs.length = i := by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k]
    simp only [eq,e]

def Eventually (p : Schedule → Prop) := ∃ js, ∀ L, Enough js L → p L

theorem Eventually.pure (h : ∀ L, p L) : Eventually p :=
  ⟨[],fun L _ => h L⟩

theorem Eventually.map (a : Eventually p) (h : ∀ L, p L → q L) : Eventually q := by
  obtain ⟨js,k⟩ := a
  exact ⟨js,fun L e => h L (k L e)⟩

theorem Eventually.both (a : Eventually p) (b : Eventually q) :
    Eventually (fun L => p L ∧ q L) := by
  obtain ⟨xs,k⟩ := a
  obtain ⟨ys,l⟩ := b
  exact ⟨xs ++ ys,fun L e =>
    ⟨k L (fun j z => e j (List.mem_append.mpr (.inl z))),
     l L (fun j z => e j (List.mem_append.mpr (.inr z)))⟩⟩

theorem Eventually.witness (a : Eventually p) : ∃ L, p L := by
  obtain ⟨js,h⟩ := a
  obtain ⟨L,e⟩ := schedule_exists js
  exact ⟨L,h L e⟩

def Below (a b : Ty) := Eventually (fun L => Refines L a b)
infix:50 " ⪯ " => Below

theorem Below.refl : a ⪯ a := .pure (fun _ => .refl)
theorem Below.trans (p : a ⪯ b) (q : b ⪯ c) : a ⪯ c :=
  (Eventually.both p q).map (fun _ h => h.1.trans h.2)
theorem Below.left : Ty.meet a b ⪯ a := .pure (fun _ => .proj (.left .same))
theorem Below.right : Ty.meet a b ⪯ b := .pure (fun _ => .proj (.right .same))
theorem Below.both (p : x ⪯ a) (q : x ⪯ b) : x ⪯ Ty.meet a b :=
  (Eventually.both p q).map (fun _ h => h.1.both h.2)
theorem Below.arr (p : a' ⪯ a) (q : b ⪯ b') : Ty.arr a b ⪯ Ty.arr a' b' :=
  (Eventually.both p q).map (fun _ h => h.1.arr h.2)
theorem Below.dist : Ty.meet (.arr a b) (.arr a c) ⪯ Ty.arr a (.meet b c) :=
  .pure (fun L => .dist L _ _ _)

theorem Below.combine (p : x ⪯ Ty.arr a b) (q : x ⪯ Ty.arr a c) :
    x ⪯ Ty.arr a (.meet b c) := (p.both q).trans dist

def four (i : Nat) (a b c d : Ty) : Job where
  value k := if k = i then paint a else if k = i+1 then paint b
    else if k = i+2 then paint c else paint d
  bound := max (max (ht 0 (paint a)) (ht 0 (paint b))) (max (ht 0 (paint c)) (ht 0 (paint d)))
  small n k := by
    repeat
      first | split | (rw [painted]; omega)

theorem s_many (i : Nat) (a b c d : Ty) :
    copies (sCase i (i+1) (i+2) (i+3)) ⪯ sTy (paint a) (paint b) (paint c) (paint d) := by
  let j := four i a b c d
  refine ⟨[j],fun L h => specialize (fun r => ?_)⟩
  obtain ⟨n,e,f⟩ := h j List.mem_cons_self r
  refine ⟨n,e,fun q => ?_⟩
  have p := s_instance L n i (i+1) (i+2) (i+3) q
  rw [f] at p
  simpa [j,four] using p

theorem k_many (i : Nat) (a b : Ty) :
    copies (kCase i (i+1)) ⪯ kTy (paint a) (paint b) := by
  let j := four i a b a b
  refine ⟨[j],fun L h => specialize (fun r => ?_)⟩
  obtain ⟨n,e,f⟩ := h j List.mem_cons_self r
  refine ⟨n,e,fun q => ?_⟩
  have p := k_instance L n i (i+1) q
  rw [f] at p
  simpa [j,four] using p

end FrontierResearch.Cube
