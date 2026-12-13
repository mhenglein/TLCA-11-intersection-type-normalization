import FrontierResearch.Counter.Folds
import FrontierResearch.Counter.TypeCode
import FrontierResearch.Counter.Equivalence

namespace FrontierResearch.Counter.Coding

def tag : Op → Nat
  | .inc => 0
  | .dec => 1
  | .zero => 2

def edge (e : Edge) := link e.1 (link (tag e.2.1) (link e.2.2.1 e.2.2.2))
def program := seq edge

variable {S : Type} {v : S → Regs} {n : S → Nat} {P : S → Program}

theorem program_inj (P Q : Program) : program P = program Q → P = Q := by
  refine seq_inj ?_ P Q
  rintro ⟨p,o,r,q⟩ ⟨i,a,j,k⟩
  cases o <;> cases a <;> simp [edge,link_eq,tag]

theorem primEntry {f} (h : Prim f) : Prim (fun s => entry (f s)) := by
  refine (h.branch (.lit 2) (((Prim.lit 2).mul h.pred).succ)).ext ?_
  intro s
  cases f s <;> rfl

theorem numberEntry (hn : Can v n) : Can v (fun s => entry (n s)) := by
  obtain ⟨_,p,e⟩ := hn
  exact ⟨_,primEntry p,fun s => by rw [e]⟩

def loadStep (i a : Nat) := link (edge (entry (i+1),.inc,0,entry i)) a

theorem loadCode (hn : Can v n) : Can v (fun s => program (loads (n s))) := by
  have body : Prim (fun s => loadStep (s 1) (s 0)) :=
    ((primEntry (Prim.arg 1).succ).pair
      ((Prim.lit 0).pair ((Prim.lit 0).pair (primEntry (Prim.arg 1))))).pair (.arg 0)
  obtain ⟨f,p,e⟩ := hn
  refine ⟨_,Prim.recN (fun _ => loadStep) p (.lit 0) body,?_⟩
  intro s; rw [e]
  change _ = program (loads (n s))
  induction n s with
  | zero => rfl
  | succ i ih => rw [repeatN,ih]; rfl

theorem bootCode (hp : Can v (fun s => program (P s))) (hn : Can v n) :
    Can v (fun s => program (boot (P s) (n s))) := by
  refine appended (c := edge) (l := fun s => loads (n s))
    (k := fun s => (P s).map relocate) (loadCode hn) ?_
  refine mapped (c := edge) (d := edge) (l := P) (fun _ => relocate) hp ?_
  intro T w π x _ hx
  unfold edge at hx
  exact ((Can.lit 2).mul hx.left).pair
    (hx.right.left.pair (hx.right.right.left.pair ((Can.lit 2).mul hx.right.right.right)))

theorem alphabet (hp : Can v (fun s => program (P s))) :
    Can v (fun s => ns (symbols (P s))) := by
  refine (Can.lit 0).pair (mapped (l := P) (c := edge) (d := id)
    (fun _ e => e.2.2.1+1) hp ?_)
  intro T w π x _ hx
  unfold edge at hx
  exact hx.right.right.left.add (Can.lit 1)

end FrontierResearch.Counter.Coding
