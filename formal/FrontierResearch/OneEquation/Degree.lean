import FrontierResearch.OneEquation.Calls
import FrontierResearch.OneEquation.Code
import FrontierResearch.Total.Completeness

namespace FrontierResearch.OneEquation
open Cube Counter Counter.Coding Total

theorem rules_iff (t : Tree) : FiniteSafe [pack (rules t)] ↔ FiniteSafe (rules t) :=
  ⟨fun h => (all_iff t).mpr (all_calls t h), safe⟩

/-- On numbers outside the syntax of one-equation lists the language is false. -/
def language (n : Nat) :=
  ∃ E : Theory, theory E = n ∧ E.length = 1 ∧ FiniteSafe E

theorem on_list (E : Theory) :
    language (theory E) ↔ E.length = 1 ∧ FiniteSafe E := by
  constructor
  · rintro ⟨F, eq, h⟩
    exact theory_inj F E eq ▸ h
  · exact fun h => ⟨E,rfl,h⟩

def shape (n : Nat) := if n = 0 then 1 else rest n

/-- This cheap extra test only works in conjunction with syntax validity. -/
theorem shape_iff (E : Theory) : shape (theory E) = 0 ↔ E.length = 1 := by
  cases E with
  | nil => decide
  | cons e E =>
    change shape (link _ (theory E)) = 0 ↔ _
    have pos (i j) : link i j ≠ 0 := Nat.succ_ne_zero _
    rw [shape, if_neg (pos _ _), rest_link]
    cases E with
    | nil => exact iff_of_true rfl rfl
    | cons _ _ => exact iff_of_false (Nat.succ_ne_zero _) (by simp)

theorem membership : PiTwo language := by
  obtain ⟨b, hb, spec⟩ := Total.member
  have test : Prim (fun s => shape (first (s 1))) :=
    (Prim.arg 1).fst.branch (.lit 1) (Prim.arg 1).fst.snd
  refine ⟨_,hb.add test,fun e => ?_⟩
  simp only [args,first_link,Nat.add_eq_zero_iff]
  constructor
  · rintro ⟨E,rfl,len,ok⟩ n
    obtain ⟨k,hk⟩ := (spec _).mp ⟨E,rfl,ok⟩ n
    exact ⟨k,hk,(shape_iff E).mpr len⟩
  · intro h
    have valid : Total.language e := by
      apply (spec e).mpr
      intro n
      obtain ⟨k,t,_⟩ := h n
      exact ⟨k,t⟩
    obtain ⟨_,_,isOne⟩ := h 0
    obtain ⟨E,rfl,ok⟩ := valid
    exact ⟨E,rfl,(shape_iff E).mp isOne,ok⟩

/-- One genuine singleton on every input. The extra universal input
is still supplied by the subject, never by a change to the equation. -/
theorem reduction (A : Nat → Prop) (h : PiTwo A) :
    ∃ f, Prim f ∧ ∀ p, ∃ E : Theory,
      f (input p) = theory E ∧ E.length = 1 ∧ (FiniteSafe E ↔ A p) := by
  obtain ⟨b,hb,spec⟩ := h
  obtain ⟨m,hm,search⟩ := binary_test hb
  have raw : Can input (fun p => theory (instanceOf m p)) := encode m
  obtain ⟨f,hf,code⟩ := packed (l := instanceOf m) raw
  refine ⟨f,hf,fun p => ⟨[pack (instanceOf m p)],code p,rfl,?_⟩⟩
  exact (rules_iff _).trans ((instance_iff hm p).trans
    ((forall_congr' (search p)).trans (spec p).symm))

theorem pi_two_complete : PiTwo language ∧
    (∀ A : Nat → Prop, PiTwo A → ∃ f, Prim f ∧ ∀ p, A p ↔ language (f (input p))) := by
  refine ⟨membership,fun A h => ?_⟩
  obtain ⟨f,hf,red⟩ := reduction A h
  refine ⟨f,hf,fun p => ?_⟩
  obtain ⟨E,e,len,ok⟩ := red p
  simp only [e,on_list,len,ok,true_and]

theorem register_complete : RegisterTwo language ∧
    (∀ A : Nat → Prop, RegisterTwo A → ∃ f, Prim f ∧ ∀ p, A p ↔ language (f (input p))) :=
  ⟨(register_iff _).mpr membership,
    fun A h => pi_two_complete.2 A ((register_iff _).mp h)⟩

end FrontierResearch.OneEquation
