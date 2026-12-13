import FrontierResearch.Counter.Machine
import FrontierResearch.Extract.Equivalence

namespace FrontierResearch.Counter
open Trace hiding n

def relocate (e : Edge) : Edge := (2*e.1, e.2.1, e.2.2.1, 2*e.2.2.2)

def entry : Nat → Nat
  | 0 => 2
  | i+1 => 2*i+1

def loads : Nat → Program
  | 0 => []
  | i+1 => (entry (i+1), .inc, 0, entry i) :: loads i

def boot (P : Program) (n : Nat) := loads n ++ P.map relocate

theorem load_mem : (p,o,r,q) ∈ loads n ↔
    ∃ i, i < n ∧ p = 2*i+1 ∧ o = .inc ∧ r = 0 ∧ q = entry i := by
  induction n with
  | zero => simp [loads]
  | succ n ih =>
    simp only [loads,List.mem_cons,Prod.mk.injEq,entry,ih]
    constructor
    · rintro (a|⟨i,h,t⟩)
      · exact ⟨n,by omega,a⟩
      · exact ⟨i,by omega,t⟩
    · rintro ⟨i,h,t⟩
      by_cases e : i = n
      · subst i; exact .inl t
      · exact .inr ⟨i,by omega,t⟩

theorem relocated : (2*p,o,r,q) ∈ boot P n ↔
    ∃ j, (p,o,r,j) ∈ P ∧ q = 2*j := by
  rw [boot,List.mem_append,load_mem,List.mem_map]
  constructor
  · rintro (⟨i,_,e,_⟩|⟨⟨a,b,c,d⟩,h,e⟩)
    · omega
    · simp only [relocate,Prod.mk.injEq] at e
      obtain ⟨eq,rfl,rfl,rfl⟩ := e
      have : a = p := by omega
      subst a
      exact ⟨d,h,rfl⟩
  · rintro ⟨j,h,rfl⟩
    exact .inr ⟨_,h,rfl⟩

theorem at_even (n : Nat) : Runs (boot P n) (2*p) s ↔ Runs P p s := by
  constructor
  · intro t
    generalize e : 2*p = x at t
    induction t generalizing p with
    | done => obtain rfl : p = 0 := by omega
              exact .done
    | step op ok _ ih =>
      subst_vars
      obtain ⟨j,h,rfl⟩ := relocated.mp op
      exact .step h ok (ih rfl)
  · intro t
    induction t with
    | done => exact .done
    | step h a _ ih => exact .step (relocated.mpr ⟨_,h,rfl⟩) a ih

theorem input_inc : update (input a) .inc 0 = input (a+1) := by
  funext i
  cases i <;> simp [input,update,put,value]

theorem boot_iff (P : Program) (n k a : Nat) (h : k ≤ n) :
    Runs (boot P n) (entry k) (input a) ↔ Accept P (a+k) := by
  induction k generalizing a with
  | zero => exact at_even (p := 1) _
  | succ k ih =>
    have step : Runs (boot P n) (entry (k+1)) (input a) ↔
        Runs (boot P n) (entry k) (update (input a) .inc 0) := by
      constructor
      · intro t
        rw [entry] at t
        generalize e : 2*k+1 = x at t
        cases t with
        | done => omega
        | @step p o r q s op _ tail =>
          rcases List.mem_append.mp op with l | l
          · obtain ⟨i,_,ei,rfl,rfl,rfl⟩ := load_mem.mp l
            obtain rfl : i = k := by omega
            exact tail
          · obtain ⟨⟨b,c,d,f⟩,_,eq⟩ := List.mem_map.mp l
            simp only [relocate,Prod.mk.injEq] at eq
            omega
      · exact fun t => .step (List.mem_append_left _ (load_mem.mpr ⟨k,h,rfl,rfl,rfl,rfl⟩))
          trivial t
    rw [step,input_inc,ih _ (by omega),show a+1+k=a+(k+1) by omega]

/- Location, guard and unit labels have disjoint ranges. A unit numbered zero is spent. -/
def pc (p : Nat) := 2*p+1
def unit (x : Nat) := 2*x+2
def symbols (P : Program) := 0 :: P.map (fun e => e.2.2.1+1)
def grow (xs : List Nat) (p r q : Nat) : Slot :=
  .grow ((((0,0),[(2,unit (r+1))]),0),
    (((1,pc q),[]),pc p) :: xs.map (fun x => (((0,unit x),[]),unit x)))

def dropUnit (xs : List Nat) (p r q : Nat) : Slot :=
  .move ((0,0,0),(1,pc q,pc p) :: (2,unit 0,unit (r+1)) ::
    xs.map (fun x => (0,unit x,unit x)))

def testZero (xs : List Nat) (p r q : Nat) : Slot :=
  .move ((0,0,0),(0,pc q,pc p) ::
    (xs.filter (fun x => x != r+1)).map (fun x => (0,unit x,unit x)))

def instruction (xs : List Nat) : Edge → Slot
  | (p,.inc,r,q) => grow xs p r q
  | (p,.dec,r,q) => dropUnit xs p r q
  | (p,.zero,r,q) => testZero xs p r q

def halt (xs : List Nat) : Slot := .stop (0,pc 0 :: xs.map unit)
def slots (P : Program) : List Slot :=
  [.mark 0,.mark 1,.mark 2,halt (symbols P)] ++ P.map (instruction (symbols P))

def table (P : Program) (p : Nat) : Instance := ⟨slots P, ((0,pc p),[(0,0)])⟩
def diagonalTable (P : Program) (n : Nat) := table (boot P n) (entry n)

end FrontierResearch.Counter
