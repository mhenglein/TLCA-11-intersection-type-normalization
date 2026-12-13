import FrontierResearch.Counter.Arithmetic

namespace FrontierResearch.Numerical
open Counter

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

def state (goals pos ok : Nat) := link goals (link pos ok)

def goals (st : Nat) := first st
def position (st : Nat) := first (rest st)
def good (st : Nat) := rest (rest st)

def instruction (i c a b : Nat) := link i (link c (link a b))

def step (op : Nat → Nat → Nat) (e stream : Nat) (_k st : Nat) : Nat :=
  let gs := goals st
  let cur := first gs
  let p := position st
  let ok := good st
  if ok = 0 then st
  else if gs = 0 then state gs p ok
  else if cur = 0 then state (rest gs) p ok
  else
    let q := grab stream p
    let i := first q
    let c := first (rest q)
    let a := first (rest (rest q))
    let b := rest (rest (rest q))
    if c = cur then
      if op e i = clause c a b then
        state (link b (link a (rest gs))) (p+1) ok
      else state gs p 0
    else state gs p 0

def run (op : Nat → Nat → Nat) (e stream c w : Nat) : Nat :=
  repeatN (fun _ st => step op e stream 0 st) (state (link c 0) 0 1) w

def check (op : Nat → Nat → Nat) (e c w : Nat) : Nat :=
  let st := run op e (rest w) c (first w)
  if goals st = 0 ∧ good st = 1 then 0 else 1

private theorem state_prim {g p o : Regs → Nat} (hg : Prim g) (hp : Prim p) (ho : Prim o) :
    Prim (fun s => state (g s) (p s) (o s)) :=
  hg.pair (hp.pair ho)

private theorem step_prim (hc : Certified op)
    {e stream k st : Regs → Nat} (he : Prim e) (hs : Prim stream)
    (_hk : Prim k) (ht : Prim st) :
    Prim (fun s => step op (e s) (stream s) (k s) (st s)) := by
  let gs : Regs → Nat := fun s => goals (st s)
  let cur : Regs → Nat := fun s => first (gs s)
  let p : Regs → Nat := fun s => position (st s)
  let ok : Regs → Nat := fun s => good (st s)
  have hg : Prim gs := by exact (Prim.fst ht).ext (fun _ => rfl)
  have hcur : Prim cur := by exact (Prim.fst hg).ext (fun _ => rfl)
  have hp : Prim p := by exact (Prim.fst (Prim.snd ht)).ext (fun _ => rfl)
  have ho : Prim ok := by exact (Prim.snd (Prim.snd ht)).ext (fun _ => rfl)
  let q : Regs → Nat := fun s => grab (stream s) (p s)
  have hq : Prim q := grab_prim hs hp
  let ii : Regs → Nat := fun s => first (q s)
  let rr : Regs → Nat := fun s => rest (q s)
  let cc : Regs → Nat := fun s => first (rr s)
  let aa : Regs → Nat := fun s => first (rest (rr s))
  let bb : Regs → Nat := fun s => rest (rest (rr s))
  have hi : Prim ii := by exact (Prim.fst hq).ext (fun _ => rfl)
  have hqr : Prim rr := by exact (Prim.snd hq).ext (fun _ => rfl)
  have hcc : Prim cc := by exact (Prim.fst hqr).ext (fun _ => rfl)
  have har : Prim (fun s => rest (rr s)) := Prim.snd hqr
  have haa : Prim aa := by exact (Prim.fst har).ext (fun _ => rfl)
  have hbb : Prim bb := by exact (Prim.snd har).ext (fun _ => rfl)
  have hop : Prim (fun s => op (e s) (ii s)) := hc he hi
  let cl : Regs → Nat := fun s => clause (cc s) (aa s) (bb s)
  have hcl : Prim cl := hcc.pair (haa.pair hbb)
  let valid : Regs → Nat := fun s =>
    state (link (bb s) (link (aa s) (rest (gs s)))) ((p s)+1) (ok s)
  have hvalid : Prim valid := by
    exact state_prim (hbb.pair (haa.pair (Prim.snd hg))) hp.succ ho
  let bad : Regs → Nat := fun s => state (gs s) (p s) 0
  have hbad : Prim bad := state_prim hg hp (Prim.lit 0)
  let address : Regs → Nat := fun s =>
    if cc s = cur s then valid s else bad s
  have haddress : Prim address := by
    exact (Prim.eq hcc hcur hvalid hbad).ext (fun _ => rfl)
  let validOrBad : Regs → Nat := fun s =>
    if op (e s) (ii s) = cl s then valid s else bad s
  have hver : Prim validOrBad := by
    exact (Prim.eq hop hcl hvalid hbad).ext (fun _ => rfl)
  let checked : Regs → Nat := fun s =>
    if cc s = cur s then validOrBad s else bad s
  have hchecked : Prim checked := by
    exact (Prim.eq hcc hcur hver hbad).ext (fun _ => rfl)
  let base : Regs → Nat := fun s => state (rest (gs s)) (p s) (ok s)
  have hbase : Prim base := state_prim (Prim.snd hg) hp ho
  let headChecked : Regs → Nat := fun s =>
    if cur s = 0 then base s else checked s
  have hhead : Prim headChecked := by
    exact (Prim.eq hcur (Prim.lit 0) hbase hchecked).ext (fun _ => rfl)
  let empty : Regs → Nat := fun s => state (gs s) (p s) (ok s)
  have hempty : Prim empty := state_prim hg hp ho
  let nonempty : Regs → Nat := fun s =>
    if gs s = 0 then empty s else headChecked s
  have hnonempty : Prim nonempty := by
    exact (Prim.eq hg (Prim.lit 0) hempty hhead).ext (fun _ => rfl)
  let out : Regs → Nat := fun s => if ok s = 0 then st s else nonempty s
  have hout : Prim out := by
    exact (Prim.eq ho (Prim.lit 0) ht hnonempty).ext (fun _ => rfl)
  exact hout.ext (fun s => by
    simp only [step, gs, cur, p, ok, q, ii, rr, cc, aa, bb, cl, valid, bad,
      address, validOrBad, checked, base, headChecked, empty, nonempty, out,
      goals, position, good]
    repeat first | split)

theorem check_prim (h : Certified op) {e c w : Regs → Nat}
    (a : Prim e) (b : Prim c) (d : Prim w) :
    Prim (fun s => check op (e s) (c s) (w s)) := by
  let pe : Regs → Nat := fun s => e s
  let pc : Regs → Nat := fun s => c s
  let pw : Regs → Nat := fun s => w s
  let stream : Regs → Nat := fun s => rest (pw s)
  let fuel : Regs → Nat := fun s => first (pw s)
  let initial : Regs → Nat := fun s => state (link (pc s) 0) 0 1
  have hpe : Prim pe := a
  have hpc : Prim pc := b
  have hpw : Prim pw := d
  have hs : Prim stream := (Prim.snd d).ext (fun _ => rfl)
  have hf : Prim fuel := (Prim.fst d).ext (fun _ => rfl)
  have hi : Prim initial := by
    exact state_prim (hpc.pair (Prim.lit 0)) (Prim.lit 0) (Prim.lit 1)
  have hps : Prim (fun s => pe (skip2 s)) := hpe.shift
  have hss : Prim (fun s => stream (skip2 s)) := hs.shift
  have hbody : Prim (fun s => step op (pe (skip2 s)) (stream (skip2 s)) (s 1) (s 0)) := by
    exact step_prim h hps hss (Prim.arg 1) (Prim.arg 0)
  have hrun : Prim (fun s =>
      repeatN (fun _ st => step op (pe s) (stream s) 0 st)
        (initial s) (fuel s)) := by
    exact (Prim.recN (fun rs _ st => step op (pe rs) (stream rs) 0 st)
      hf hi hbody).ext (fun _ => rfl)
  let fin : Regs → Nat := fun s =>
    repeatN (fun _ st => step op (pe s) (stream s) 0 st)
      (initial s) (fuel s)
  let gg : Regs → Nat := fun s => goals (fin s)
  let ok : Regs → Nat := fun s => good (fin s)
  have hfin : Prim fin := hrun
  have hgg : Prim gg := (Prim.fst hfin).ext (fun _ => rfl)
  have hok : Prim ok := by
    exact (Prim.snd (Prim.snd hfin)).ext (fun _ => rfl)
  let done : Regs → Nat := fun s => if ok s = 1 then 0 else 1
  have hdone : Prim done :=
    Prim.eq hok (Prim.lit 1) (Prim.lit 0) (Prim.lit 1)
  let result : Regs → Nat := fun s => if gg s = 0 then done s else 1
  have hresult : Prim result :=
    (Prim.eq hgg (Prim.lit 0) hdone (Prim.lit 1)).ext (fun _ => rfl)
  exact hresult.ext (fun s => by
    simp only [check, run, fin, initial, fuel, stream, pw, pc, pe, gg, ok,
      done, result, goals, good]
    by_cases hg :
        first (repeatN (fun _ st => step op (e s) (rest (w s)) 0 st)
          (state (link (c s) 0) 0 1) (first (w s))) = 0
    · by_cases ho :
          rest (rest (repeatN (fun _ st => step op (e s) (rest (w s)) 0 st)
            (state (link (c s) 0) 0 1) (first (w s)))) = 1 <;> simp [hg, ho]
    · simp [hg])

private inductive Kont (op : Nat → Nat → Nat) (e : Nat) : Nat → Type where
  | root : Kont op e c
  | afterB (i c a b : Nat) (h : op e i = clause c a b)
      (k : Kont op e c) : Kont op e b
  | afterA (i c a b : Nat) (h : op e i = clause c a b)
      (pb : Proved op e b) (k : Kont op e c) : Kont op e a

private inductive Out (op : Nat → Nat → Nat) (e : Nat) : Type where
  | active {c : Nat} (k : Kont op e c) : Out op e
  | done {c : Nat} (p : Proved op e c) : Out op e

private def eraseKont {op : Nat → Nat → Nat} {e c : Nat} : Kont op e c → Nat
  | .root => 0
  | .afterB _ _ a _ _ k => link a (eraseKont k)
  | .afterA _ _ _ _ _ _ k => eraseKont k

private def eraseOut {op : Nat → Nat → Nat} {e : Nat} : Out op e → Nat
  | .active (c := c) k => link c (eraseKont k)
  | .done _ => 0

private def resume {op : Nat → Nat → Nat} {e c : Nat}
    (k : Kont op e c) (p : Proved op e c) : Out op e :=
  match k with
  | .root => .done p
  | .afterB i c a b h k => .active (.afterA i c a b h p k)
  | .afterA i c a b h pb k => resume k (.step i h p pb)

private theorem erase_resume {op : Nat → Nat → Nat} {e c : Nat}
    (k : Kont op e c) (p : Proved op e c) : eraseOut (resume k p) = eraseKont k := by
  induction k with
  | root => simp [resume, eraseOut, eraseKont]
  | afterB => simp [resume, eraseOut, eraseKont]
  | afterA i c a b h pb k ih =>
      simpa [resume, eraseOut, eraseKont] using ih (Proved.step i h p pb)

private theorem eraseOut_zero {op : Nat → Nat → Nat} {e : Nat} (x : Out op e)
    (hx : eraseOut x = 0) : ∃ c, ∃ p : Proved op e c, x = .done p := by
  cases x with
  | active k => simp [eraseOut, eraseKont, link] at hx
  | done p => exact ⟨_, p, rfl⟩

private theorem good_step_back (op : Nat → Nat → Nat) (e stream k st : Nat)
    (h : good (step op e stream k st) = 1) : good st = 1 := by
  by_cases h0 : good st = 0
  · have hz : good (step op e stream k st) = 0 := by simp [step, h0]
    omega
  · have h0' : rest (rest st) ≠ 0 := by simpa [good] using h0
    by_cases hgs : goals st = 0
    · simp [step, state, good, h0', hgs] at h
      exact h
    by_cases hcur : first (goals st) = 0
    · simp [step, state, good, h0', hgs, hcur] at h
      exact h
    by_cases hcc : first (rest (grab stream (position st))) = first (goals st)
    · by_cases hop : op e (first (grab stream (position st))) =
          clause (first (goals st))
            (first (rest (rest (grab stream (position st)))))
            (rest (rest (rest (grab stream (position st)))))
      · simp [step, state, good, h0', hgs, hcur, hcc, hop] at h
        exact h
      · simp [step, state, good, h0', hgs, hcur, hcc, hop] at h
    · simp [step, state, good, h0', hgs, hcur, hcc] at h

end FrontierResearch.Numerical
