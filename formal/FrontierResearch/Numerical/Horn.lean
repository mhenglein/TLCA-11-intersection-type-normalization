import FrontierResearch.Counter.ListCode

namespace FrontierResearch.Numerical
open Counter Counter.Coding

def clause (c a b : Nat) := link c (link a b)

inductive Proved (op : Nat → Nat → Nat) (e : Nat) : Nat → Prop where
  | base : Proved op e 0
  | step (i : Nat) : op e i = clause c a b →
      Proved op e a → Proved op e b → Proved op e c

def Certified (op : Nat → Nat → Nat) :=
  ∀ {e i : Regs → Nat}, Prim e → Prim i → Prim (fun s => op (e s) (i s))

def grab (x j : Nat) := first (repeatN (fun _ a => rest a) x j)

theorem grab_prim {x j : Regs → Nat} (hx : Prim x) (hj : Prim j) :
    Prim (fun s => grab (x s) (j s)) := by
  have hr : Prim (fun s => rest (s 0)) := (Prim.arg 0).snd
  unfold grab
  exact (Prim.fst (Prim.recN (fun _ _ a => rest a) hj hx hr)).ext (fun s => rfl)

theorem grab_zero (x) : grab x 0 = first x := rfl

theorem grab_link (x y j) : grab (link x y) (j+1) = grab y j := by
  unfold grab
  rw [from_first,rest_link]

theorem grab_empty (j) : grab 0 j = 0 := by
  have h : repeatN (fun _ a => rest a) 0 j = 0 := by
    induction j with
    | zero => rfl
    | succ _ ih => rw [repeatN,ih]; rfl
  rw [grab,h]; rfl

/-- A state pairs a goal stack and a stream of instructions. The number
zero is reserved for failure. A zero goal is an immediate proof. -/
def step (op : Nat → Nat → Nat) (e st : Nat) :=
  let gs := first st
  let w := rest st
  let cmd := first w
  let i := first cmd
  let a := first (rest cmd)
  let b := rest (rest cmd)
  if gs = 0 then st
  else if first gs = 0 then link (rest gs) w
  else if op e i = clause (first gs) a b then
    link (link b (link a (rest gs))) (rest w)
  else 0

def run (op : Nat → Nat → Nat) (e st fuel : Nat) :=
  repeatN (fun _ => step op e) st fuel

def check (op : Nat → Nat → Nat) (e c w : Nat) :=
  let st := run op e (link (link c 0) (rest w)) (first w)
  if st = 0 then 1 else first st

private theorem step_prim (h : Certified op) {e x : Regs → Nat}
    (he : Prim e) (hx : Prim x) : Prim (fun s => step op (e s) (x s)) := by
  have gs := hx.fst
  have w := hx.snd
  have cmd := w.fst
  have a := cmd.snd.fst
  have b := cmd.snd.snd
  have ok := (h he cmd.fst).eq (gs.fst.pair (a.pair b))
    ((b.pair (a.pair gs.snd)).pair w.snd) (.lit 0)
  exact gs.branch hx (gs.fst.branch (gs.snd.pair w) ok)

theorem check_prim (h : Certified op) {e c w : Regs → Nat}
    (a : Prim e) (b : Prim c) (d : Prim w) :
    Prim (fun s => check op (e s) (c s) (w s)) := by
  have finish := Prim.recN (fun s _ => step op (e s)) d.fst
    ((b.pair (.lit 0)).pair d.snd) (step_prim h a.shift (.arg 0))
  exact finish.branch (.lit 1) finish.fst

variable {op : Nat → Nat → Nat} {e st c : Nat}

/-- Backwards invariant. A malformed instruction cannot invent a proof
since we compare the whole generated clause with the required one. -/
private def Valid (op : Nat → Nat → Nat) (e st : Nat) :=
  st ≠ 0 ∧ ∀ j, Proved op e (grab (first st) j)

private theorem back (h : Valid op e (step op e st)) : Valid op e st := by
  unfold step at h
  dsimp only at h
  by_cases empty : first st = 0
  · rw [if_pos empty] at h
    exact h
  have nz : st ≠ 0 := by intro k; apply empty; rw [k]; rfl
  rw [if_neg empty] at h
  by_cases base : first (first st) = 0
  · rw [if_pos base] at h
    have k := h.2
    rw [first_link] at k
    refine ⟨nz,fun j => ?_⟩
    cases j with
    | zero => rw [grab_zero,base]; exact .base
    | succ j => rw [grab,from_first]; exact k j
  rw [if_neg base] at h
  split at h
  next guard =>
    have k := h.2
    rw [first_link] at k
    refine ⟨nz,fun j => ?_⟩
    cases j with
    | zero =>
      rw [grab_zero]
      refine .step _ guard ?_ ?_
      · simpa only [grab_link,grab_zero,first_link] using k (0+1)
      · simpa only [grab_zero,first_link] using k 0
    | succ j =>
      have t := k (j+1+1)
      rw [grab_link,grab_link] at t
      rw [grab,from_first]
      exact t
  next => exact False.elim (h.1 rfl)

theorem verified (h : check op e c w = 0) : Proved op e c := by
  let st := link (link c 0) (rest w)
  have k : Valid op e (run op e st (first w)) := by
    unfold check at h
    dsimp only at h
    split at h
    · contradiction
    next n =>
      refine ⟨n,fun j => ?_⟩
      change first (run op e st (first w)) = 0 at h
      rw [h,grab_empty]
      exact .base
  have go (i) : Valid op e (run op e st i) → Valid op e st := by
    induction i with
    | zero => exact id
    | succ i ih => exact fun x => ih (back x)
  have p := (go _ k).2 0
  simpa only [st,first_link,grab_zero] using p

def pushAll (xs : List Nat) (w : Nat) := xs.foldr link w

private theorem run_succ (op e st n) : run op e st (n+1) = run op e (step op e st) n := by
  unfold run
  rw [from_first]

private theorem run_add (op e st i j) :
    run op e st (i+j) = run op e (run op e st i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change step op e (run op e st (i+j)) = step op e (run op e (run op e st i) j)
    rw [ih]

private theorem link_pos (a b) : link a b ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt
  (Nat.zero_le _) (rest_lt _ _))

/-- One proof consumes a finite number of ticks and a prefix of commands,
independently of the pending goals and the remaining command stream. -/
theorem proof_prefix (h : Proved op e c) :
    ∃ xs : List Nat, ∃ k : Nat, ∀ gs w,
      run op e (link (link c gs) (pushAll xs w)) k = link gs w := by
  have pop : ∃ xs : List Nat, ∃ k : Nat, ∀ gs w,
      run op e (link (link 0 gs) (pushAll xs w)) k = link gs w := by
    refine ⟨[],1,fun gs w => ?_⟩
    change step op e (link (link 0 gs) w) = _
    simp only [step,first_link,rest_link,link_pos,if_false,if_true]
  induction h with
  | base => exact pop
  | @step c a b i guard _ _ ha hb =>
    by_cases z : c = 0
    · subst c; exact pop
    obtain ⟨ys,j,y⟩ := ha
    obtain ⟨xs,k,x⟩ := hb
    refine ⟨link i (link a b) :: (xs ++ ys),k+j+1,fun gs w => ?_⟩
    have t : pushAll (link i (link a b) :: (xs ++ ys)) w =
        link (link i (link a b)) (pushAll xs (pushAll ys w)) := by
      simp only [pushAll,List.foldr_cons,List.foldr_append]
    rw [t,run_succ]
    simp only [step,first_link,rest_link,link_pos,z,guard,if_false,if_true]
    rw [run_add,x,y]

theorem exact_check (op : Nat → Nat → Nat) (e c : Nat) :
    Proved op e c ↔ ∃ w, check op e c w = 0 := by
  constructor
  · intro h
    obtain ⟨xs,k,p⟩ := proof_prefix h
    exact ⟨link k (pushAll xs 0),by
      simp only [check,first_link,rest_link,p,link_pos,if_false]⟩
  · rintro ⟨_,h⟩
    exact verified h

/-- The certificate for 9 needs two nontrivial commands and the proper
premise order. For the same table no stream can prove 1. -/
def table (_e i : Nat) :=
  if i = 0 then clause 9 0 2 else clause 2 0 0

theorem controls :
    (∃ w, check table 0 9 w = 0) ∧ (∀ w, check table 0 1 w ≠ 0) ∧
    check table 0 9 0 ≠ 0 := by
  refine ⟨(exact_check _ _ _).mp (.step 0 rfl .base (.step 1 rfl .base .base)),?_,?_⟩
  · intro w h
    have k : Proved table 0 1 := verified h
    cases k with
    | step i guard _ _ =>
      unfold table at guard
      have u := congrArg first guard
      split at u <;> simp only [clause,first_link] at u <;> contradiction
  · change (if link (link 9 0) 0 = 0 then 1 else first (link (link 9 0) 0)) ≠ 0
    simp only [link_pos,if_false,first_link,ne_eq,not_false_eq_true]

end FrontierResearch.Numerical
