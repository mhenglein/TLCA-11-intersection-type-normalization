import FrontierResearch.Counter.BlocksExpr

namespace FrontierResearch.Counter
namespace Blocks

def loc (w p : Nat) := if p = 0 then 0 else w+p

def reg (m : Nat) : Nat → Nat
  | 0 => 2
  | i+1 => m+3+i

def transport (w m : Nat) (e : Edge) : Edge :=
  (loc w e.1,e.2.1,reg m e.2.2.1,loc w e.2.2.2)

theorem loc_inj (w i j : Nat) (h : loc w i = loc w j) : i = j := by
  unfold loc at h; split at h <;> split at h <;> omega

theorem reg_inj (m i j : Nat) : reg m i = reg m j ↔ i = j := by
  cases i <;> cases j <;> simp [reg] <;> omega

theorem project (s : Regs) (m : Nat) (o : Op) (r : Nat) :
    update s o (reg m r) ∘ reg m = update (s ∘ reg m) o r := by
  funext i; simp [update,put,reg_inj]

variable {P A : Program} {w m p : Nat} {s : Regs}

theorem continuation (A : Program) (w m : Nat) (h : Runs P p (s ∘ reg m)) :
    Runs (A ++ P.map (transport w m)) (loc w p) s := by
  generalize e : s ∘ reg m = t at h
  induction h generalizing s with
  | done => exact .done
  | @step p o r q t mem en _ ih =>
    subst t
    have use : (loc w p,o,reg m r,loc w q) ∈ A ++ P.map (transport w m) :=
      List.mem_append_right _ (List.mem_map_of_mem mem)
    exact .step use en (ih (project _ _ _ _))

theorem reflect (ha : Inside 1 (1+w) A)
    (h : Runs (A ++ P.map (transport w m)) (loc w p) s) : Runs P p (s ∘ reg m) := by
  generalize e : loc w p = j at h
  induction h generalizing p with
  | done =>
    have eq := loc_inj w p 0 e
    subst p; exact .done
  | @step j o r q t mem en _ ih =>
    rcases List.mem_append.mp mem with l | l
    · have u : 1 ≤ j ∧ j < 1+w := ha _ l
      unfold loc at e; split at e <;> omega
    · obtain ⟨⟨a,b,c,d⟩,h,k⟩ := List.mem_map.mp l
      simp only [transport,Prod.mk.injEq] at k
      obtain ⟨rfl,rfl,rfl,rfl⟩ := k
      have eq := loc_inj _ _ _ e
      subst p
      exact .step h en (by rw [← project]; exact ih rfl)

theorem frontend (A : Program) (w : Nat) (P : Program) (m : Nat) :
    At (A ++ P.map (transport w m)) 1 (1+w) A := by
  intro e l r
  rw [List.mem_append,or_iff_left]
  intro h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  change 1 ≤ loc w x.1 at l
  change loc w x.1 < 1+w at r
  unfold loc at l r
  split at l <;> split at r <;> omega

def source (i : Nat) := if i = 0 then 0 else 1

theorem source_input (n : Nat) : input n ∘ source = input n := by
  funext i; cases i <;> rfl

end Blocks

open Blocks

/-- The continuation may be nondeterministic. No upper bound on its runs is needed. -/
theorem precompose {f : Regs → Nat} (hf : Prim f) (P : Program) :
    ∃ Q : Program, ∀ n, Accept Q n ↔ Accept P (f (input n)) := by
  obtain ⟨F,⟨⟨m,hm⟩,w,_,make⟩,hF⟩ := built hf source 2
    (by intro i; unfold source; split <;> decide)
  obtain ⟨A,hA,out⟩ := make 1 (loc w 1) (by decide)
  refine ⟨A ++ P.map (transport w m),fun n => ?_⟩
  have ready : F (input n) ∘ reg m = input (f (input n)) := by
    funext i
    cases i with
    | zero =>
      change F (input n) 2 = f (input n)
      rw [(hF _).1,source_input]
    | succ i =>
      change F (input n) (m+3+i) = 0
      rw [hm _ _ (by omega)]; simp [input]
  unfold Accept
  rw [out _ (frontend A w P m),← ready]
  exact ⟨reflect hA,continuation _ _ _⟩

theorem prep_controls (P : Program) :
    ∃ I Z D, ∀ n, (Accept I n ↔ Accept P n) ∧ (Accept Z n ↔ Accept P 0) ∧
      (Accept D n ↔ Accept P (n+n)) := by
  obtain ⟨I,hI⟩ := precompose (.arg 0) P
  obtain ⟨Z,hZ⟩ := precompose (.lit 0) P
  obtain ⟨D,hD⟩ := precompose (.loop (.arg 0) (.arg 0) (.succ (.arg 0))) P
  have e (n k : Nat) : iterate (fun s => s 0 + 1) (input n) n k = n+k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate]; rw [ih]; rfl
  refine ⟨I,Z,D,fun n => ⟨hI n,hZ n,?_⟩⟩
  rw [← e n n]; exact hD n

end FrontierResearch.Counter
