import FrontierResearch.Loops.Sound

namespace FrontierResearch.Loops
open Effective

/-- All syntax occurrences, with free indices relative to each occurrence. -/
def parts : Term → List Term
  | .var i => [.var i]
  | .lam b => .lam b :: parts b
  | .app f u => .app f u :: (parts f ++ parts u)

theorem part_iff : t ∈ parts m ↔ Inside t m := by
  constructor
  · induction m with
    | var i => simp only [parts,List.mem_singleton]; rintro rfl; exact .here
    | lam b ih =>
      simp only [parts,List.mem_cons]
      rintro (rfl | h)
      · exact .here
      · exact .body (ih h)
    | app f u ih ik =>
      simp only [parts,List.mem_cons,List.mem_append]
      rintro (rfl | h | h)
      · exact .here
      · exact .left (ih h)
      · exact .right (ik h)
  · intro h
    induction h with
    | here => cases t <;> simp [parts]
    | left _ ih => exact List.mem_cons_of_mem _ (List.mem_append_left _ ih)
    | right _ ih => exact List.mem_cons_of_mem _ (List.mem_append_right _ ih)
    | body _ ih => exact List.mem_cons_of_mem _ ih

/-- Identity beyond the supplied finite prefix. -/
def image (xs : List Term) (i : Nat) := xs[i]?.getD (.var i)

theorem agree (m : Term) (e : ∀ i, i < width m → s i = t i) : subst s m = subst t m := by
  induction m generalizing s t with
  | var i => exact e i (Nat.lt_succ_self i)
  | app f u ih ik =>
    have l := ih (s := s) (t := t) (fun i h => e i (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)))
    have r := ik (s := s) (t := t) (fun i h => e i (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _)))
    simp only [subst,l,r]
  | lam b ih =>
    apply congrArg Term.lam
    apply ih
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      have eq := e j (by simp only [width]; omega)
      simp only [lift,eq]

theorem finite_image (t : Term) (s : Nat → Term) :
    ∃ xs : List Term, subst (image xs) t = subst s t := by
  refine ⟨List.ofFn (fun i : Fin (width t) => s i),agree t ?_⟩
  intro i hi
  simp [image,hi]

def follows : List Term → Term → Term → Bool
  | [], m, n => decide (m = n)
  | x :: xs, m, n => decide (x ∈ next m) && follows xs x n

theorem follows_sound (h : follows xs m n = true) : Steps m n := by
  induction xs generalizing m with
  | nil => simp [follows] at h; subst n; exact .refl _
  | cons x xs ih =>
    simp only [follows,Bool.and_eq_true,decide_eq_true_eq,mem_next] at h
    exact .cons h.1 (ih h.2)

theorem follows_complete (p : Steps m n) : ∃ xs, follows xs m n = true := by
  induction p with
  | refl => exact ⟨[],by simp [follows]⟩
  | @cons m x n st _ ih =>
    obtain ⟨xs,h⟩ := ih
    exact ⟨x :: xs,by simp [follows,h,mem_next.mpr st]⟩

structure Certificate where
  packet : Packet
  stem : List Term
  focus : Term
  first : Term
  tail : List Term
  last : Term
  images : List Term

/-- The first edge must be real. Both surrounding path lists may be empty. -/
def check (E : Theory) (c : Certificate) : Bool :=
  valid E c.packet &&
  follows c.stem c.packet.subject c.focus &&
  decide (c.first ∈ next c.focus) &&
  follows c.tail c.first c.last &&
  decide (subst (image c.images) c.focus ∈ parts c.last)

theorem checked (h : check E c = true) : Witness E := by
  simp only [check,valid,Bool.and_eq_true,decide_eq_true_eq,mem_next,part_iff] at h
  obtain ⟨⟨⟨⟨⟨_,t⟩,p⟩,e⟩,q⟩,k⟩ := h
  exact ⟨_,_,_,_,c.packet.tree.sound t,follows_sound p,_,_,_,e,follows_sound q,k⟩

theorem certificate_iff : Witness E ↔ ∃ c, check E c = true := by
  refine ⟨?_,fun ⟨_,h⟩ => checked h⟩
  rintro ⟨g,m,a,t,ty,p,u,v,s,e,q,occ⟩
  let xs := List.ofFn (fun i : Fin (width m) => g i)
  have wt : width m ≤ xs.length := by simp [xs]
  have ht : Has E (lookup xs) m a := ty.restrict _ (by
    intro i hi
    simp [lookup,xs,hi])
  obtain ⟨d,hd⟩ := derivation_iff.mp ht
  obtain ⟨σ,hσ⟩ := finite_image t s
  obtain ⟨pre,hpre⟩ := follows_complete p
  obtain ⟨post,hpost⟩ := follows_complete q
  refine ⟨⟨⟨xs,m,a,d⟩,pre,t,u,post,v,σ⟩,?_⟩
  simp [check,valid,hd,wt,hpre,hpost,mem_next.mpr e,hσ,part_iff.mpr occ]

theorem check_unsafe (h : check E c = true) : ¬ FiniteSafe E := sound (checked h)

end FrontierResearch.Loops
