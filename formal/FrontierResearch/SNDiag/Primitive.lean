import FrontierResearch.SNDiag.Pair
import FrontierResearch.Counter.Machine

namespace FrontierResearch.SNDiag
open Marker Counter

def Env (s : Regs) (ρ : Nat → Term) := ∀ i, NatAt (s i) (ρ i)

def Represents (f : Regs → Nat) (m : Term) :=
  ∀ s ρ, Env s ρ → NatAt (f s) (subst ρ m)

theorem Env.push2 (h : Env s ρ) (uok : NatAt i u) (vok : NatAt a v) :
    Env (args s i a) (snoc v (snoc u ρ)) := by
  intro j
  match j with
  | 0 => exact vok
  | 1 => exact uok
  | j+2 => exact h j

def body (b : Term) := pair (.app next (.var 1)) b
def handle (b : Term) := Term.lam (.lam (body b))

theorem handle_ok (hb : Represents f b) (env : Env s ρ)
    (hi : NatAt i x) (ha : NatAt a y) :
    PairAt (i+1) (f (args s i a)) (.app (.app (subst ρ (handle b)) x) y) := by
  apply (pair_stable _ _).back ((call ρ (.lam (body b)) hi.sn).left y)
  apply (pair_stable _ _).back (call (snoc x ρ) (body b) ha.sn)
  exact pair_ok hi.succ (hb _ _ (env.push2 hi ha))

def tick (b : Term) := Term.lam (.app (.var 0) (rename Nat.succ (handle b)))

theorem tick_ok (hb : Represents f b) (env : Env s ρ) (hp : PairAt i a p) :
    PairAt (i+1) (f (args s i a)) (.app (subst ρ (tick b)) p) := by
  apply (pair_stable _ _).back
    (call ρ (.app (.var 0) (rename Nat.succ (handle b))) ((pair_stable i a).sn hp))
  rw [subst,realize_push]
  have h := handle_ok hb env (num_ok i) (num_ok a)
  have sn := sn_fun (sn_fun ((pair_stable _ _).sn h))
  exact hp _ (pair_stable _ _) _ sn (fun _ _ => handle_ok hb env)

def recursor (n z b : Term) :=
  Term.app (.app (.app n (tick b)) (pair zero z)) zero

theorem recursor_ok (hn : Represents n x) (hz : Represents z y) (hb : Represents f b) :
    Represents (fun s => iterate f s (z s) (n s)) (recursor x y b) := by
  intro s ρ env
  have base := pair_ok zero_ok (hz _ _ env)
  have sn := sn_fun ((pair_stable _ _).sn (tick_ok hb env base))
  have h := hn s ρ env (fun i => PairAt i (iterate f s (z s) i))
    (fun _ => pair_stable _ _) _ sn
    (fun _ _ p => tick_ok hb env p) _ base
  exact take_second h

/-- A realizer for every primitive expression, uniform in all environments. -/
theorem represent (h : Prim f) : ∃ m, Represents f m := by
  induction h with
  | lit n => exact ⟨num n,fun _ ρ _ => by rw [sub_num]; exact num_ok n⟩
  | arg i => exact ⟨.var i,fun _ _ env => env i⟩
  | succ _ ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨.app next x,fun s ρ env => (hx s ρ env).succ⟩
  | loop _ _ _ hn hz hb =>
    obtain ⟨x,k⟩ := hn
    obtain ⟨y,l⟩ := hz
    obtain ⟨b,p⟩ := hb
    exact ⟨_,recursor_ok k l p⟩

end FrontierResearch.SNDiag
