import FrontierResearch.Total.Hardness
import FrontierResearch.Counter.BlocksExit

namespace FrontierResearch.Total
open Counter

/-- A decidable relation on triples. Its two finite programs recognize
complementary sets on *all* inputs, even malformed triple codes. -/
def RegisterTwo (A : Nat → Prop) :=
  ∃ yes no : Program, (∀ x, Accept no x ↔ ¬ Accept yes x) ∧
    ∀ p, A p ↔ ∀ n, ∃ j, Accept yes (link (link p n) j)

/-- Substitute primitive expressions for the input registers. Inside a
loop, keep the accumulator and index and shift the expressions by two. -/
private theorem plug {f : Regs → Nat} (h : Prim f)
    (v : Regs → Regs) (hv : ∀ i, Prim (fun s => v s i)) :
    Prim (fun s => f (v s)) := by
  induction h generalizing v with
  | lit n => exact .lit n
  | arg i => exact hv i
  | succ _ ih => exact .succ (ih v hv)
  | @loop n z b _ _ _ hn hz hb =>
    let u : Regs → Regs := fun s => args (v (skip2 s)) (s 1) (s 0)
    have hu : ∀ i, Prim (fun s => u s i)
      | 0 => .arg 0
      | 1 => .arg 1
      | i+2 => (hv i).shift
    refine (Prim.loop (hn v hv) (hz v hv) (hb u hu)).ext ?_
    intro s
    change _ = iterate b (v s) (z (v s)) (n (v s))
    generalize n (v s) = k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate,iterate,ih]; rfl

private theorem liftPair {b : Regs → Nat} (h : Prim b)
    {x y : Regs → Nat} (hx : Prim x) (hy : Prim y) :
    Prim (fun s => b (args (input 0) (x s) (y s))) := by
  apply plug h (fun s => args (input 0) (x s) (y s))
  intro i
  match i with
  | 0 => exact hy
  | 1 => exact hx
  | _+2 => exact (Prim.lit 0).ext (by intro s; simp [args,input])

private theorem zero_test (x : Nat) : Accept [(1,.zero,0,0)] x ↔ x = 0 := by
  constructor
  · intro h
    cases h with
    | step mem en _ =>
      simp only [List.mem_singleton,Prod.mk.injEq] at mem
      obtain ⟨_,rfl,rfl,_⟩ := mem
      exact en
  · intro h
    exact .step (List.mem_singleton.mpr rfl) h .done

private theorem pos_test (x : Nat) : Accept [(1,.dec,0,0)] x ↔ x ≠ 0 := by
  constructor
  · intro h
    cases h with
    | step mem en _ =>
      simp only [List.mem_singleton,Prod.mk.injEq] at mem
      obtain ⟨_,rfl,rfl,_⟩ := mem
      exact Nat.ne_of_gt en
  · intro h
    exact .step (List.mem_singleton.mpr rfl) (Nat.pos_of_ne_zero h) .done

theorem register_of_primitive (h : PiTwo A) : RegisterTwo A := by
  obtain ⟨b,hb,spec⟩ := h
  have t := liftPair hb (Prim.arg 0).fst (Prim.arg 0).snd
  obtain ⟨yes,y⟩ := Counter.precompose t [(1,.zero,0,0)]
  obtain ⟨no,n⟩ := Counter.precompose t [(1,.dec,0,0)]
  refine ⟨yes,no,fun x => ?_,fun p => ?_⟩
  · rw [n,y,pos_test,zero_test]
  · rw [spec]
    apply forall_congr'
    intro i
    apply exists_congr
    intro j
    rw [y,zero_test]
    simp only [input,if_true,first_link,rest_link]

/-- A witness pairs the relation's third argument with an accepting
computation. In this direction even a semidecidable relation suffices. -/
theorem primitive_of_acceptance (P : Program)
    (spec : ∀ p, A p ↔ ∀ n, ∃ j, Accept P (link (link p n) j)) : PiTwo A := by
  have t := liftPair (Choices.primitive P)
    ((Prim.arg 1).pair (Prim.arg 0).fst) (Prim.arg 0).snd
  refine ⟨_,t,fun p => ?_⟩
  rw [spec]
  apply forall_congr'
  intro n
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨k,a⟩ := (Choices.exact_test _ _).mp h
    exact ⟨link j k,by simp only [args,first_link,rest_link]; exact a⟩
  · rintro ⟨w,h⟩
    exact ⟨first w,(Choices.exact_test _ _).mpr ⟨rest w,h⟩⟩

theorem register_iff (A : Nat → Prop) : RegisterTwo A ↔ PiTwo A := by
  constructor
  · rintro ⟨yes,_,_,h⟩
    exact primitive_of_acceptance yes h
  · exact register_of_primitive

end FrontierResearch.Total
