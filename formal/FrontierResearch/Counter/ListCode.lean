import FrontierResearch.Counter.Arithmetic

namespace FrontierResearch.Counter.Coding

variable {S T α β : Type}

def seq (c : α → Nat) : List α → Nat
  | [] => 0
  | a::l => link (c a) (seq c l)

theorem length_le (c : α → Nat) (l : List α) : l.length ≤ seq c l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.lt_of_le_of_lt ih (rest_lt _ _)

/-- A primitive recursive implementation, only constrained at represented inputs. -/
def Can (v : S → Regs) (x : S → Nat) :=
  ∃ f : Regs → Nat, Prim f ∧ ∀ s, f (v s) = x s

def Ext (v : S → Regs) (w : T → Regs) (π : T → S) :=
  ∀ {x}, Can v x → Can w (fun t => x (π t))

namespace Can
variable {v : S → Regs} {f g h k : S → Nat}

theorem ext (hf : Can v f) (e : ∀ s, f s = g s) : Can v g := (funext e) ▸ hf

theorem lit (a : Nat) : Can v (fun _ => a) := ⟨_,.lit a,fun _ => rfl⟩

theorem add (hf : Can v f) (hg : Can v g) : Can v (fun s => f s + g s) := by
  obtain ⟨_,a,b⟩ := hf
  obtain ⟨_,c,d⟩ := hg
  exact ⟨_,a.add c,fun s => by rw [b,d]⟩

theorem mul (hf : Can v f) (hg : Can v g) : Can v (fun s => f s * g s) := by
  obtain ⟨_,a,b⟩ := hf
  obtain ⟨_,c,d⟩ := hg
  exact ⟨_,a.mul c,fun s => by rw [b,d]⟩

theorem ifEq (hf : Can v f) (hg : Can v g) (hh : Can v h) (hk : Can v k) :
    Can v (fun s => if f s = g s then h s else k s) := by
  obtain ⟨_,a,b⟩ := hf
  obtain ⟨_,c,d⟩ := hg
  obtain ⟨_,e,j⟩ := hh
  obtain ⟨_,l,m⟩ := hk
  exact ⟨_,a.eq c e l,fun s => by rw [b,d,j,m]⟩

theorem pair (hf : Can v f) (hg : Can v g) : Can v (fun s => link (f s) (g s)) := by
  obtain ⟨_,a,b⟩ := hf
  obtain ⟨_,c,d⟩ := hg
  exact ⟨_,a.pair c,fun s => by rw [b,d]⟩

theorem left (hf : Can v (fun s => link (f s) (g s))) : Can v f := by
  obtain ⟨_,a,b⟩ := hf
  exact ⟨_,a.fst,fun s => by rw [b,first_link]⟩

theorem right (hf : Can v (fun s => link (f s) (g s))) : Can v g := by
  obtain ⟨_,a,b⟩ := hf
  exact ⟨_,a.snd,fun s => by rw [b,rest_link]⟩

theorem cons {c : α → Nat} {x : S → α} {l : S → List α}
    (hx : Can v (fun s => c (x s))) (hl : Can v (fun s => seq c (l s))) :
    Can v (fun s => seq c (x s :: l s)) := hx.pair hl

end Can

theorem from_first (b : Nat → Nat → Nat) (z k : Nat) :
    repeatN b z (k+1) = repeatN (fun i => b (i+1)) (b 0 z) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatN,ih]; rfl

/-- One input operand followed by the remaining list, and the partial result. -/
def packed (v : S → Regs) (c : α → Nat) (d : β → Nat) :
    S × β × α × List α × Nat → Regs :=
  fun t => args (v t.1) t.2.2.2.2
    (link (seq c (t.2.2.1 :: t.2.2.2.1)) (d t.2.1))

def tick (b : Regs → Nat) (v : Regs) (i a : Nat) :=
  if first a = 0 then a else link (rest (first a)) (b (args v i a))

theorem tick_prim {b : Regs → Nat} (hb : Prim b) :
    Prim (fun s => tick b (skip2 s) (s 1) (s 0)) := by
  refine ((Prim.arg 0).fst.branch (.arg 0) ((Prim.arg 0).fst.snd.pair hb)).ext ?_
  intro s
  have e : args (skip2 s) (s 1) (s 0) = s := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  rw [tick,e]

variable {v : S → Regs} {c : α → Nat} {d : β → Nat} {b : Regs → Nat}

theorem run_fold (step : S → β → α → β)
    (hb : ∀ t, b (packed v c d t) = d (step t.1 t.2.1 t.2.2.1))
    (s : S) (l : List α) (z : β) (i m : Nat) (le : l.length ≤ m) :
    repeatN (fun j => tick b (v s) (i+j)) (link (seq c l) (d z)) m =
      link 0 (d (l.foldl (step s) z)) := by
  induction m generalizing l z i with
  | zero => cases l <;> simp_all [seq,repeatN]
  | succ m ih =>
    rw [from_first]
    have shift : (fun j => tick b (v s) (i+(j+1))) =
        (fun j => tick b (v s) (i+1+j)) := by
      funext j; rw [show i+(j+1)=i+1+j by omega]
    rw [shift]
    cases l with
    | nil =>
      have e : tick b (v s) (i+0) (link (seq c []) (d z)) = link (seq c []) (d z) := by
        simp [tick,seq]
      rw [e]; exact ih [] z (i+1) (by simp)
    | cons x l =>
      have ne : link (c x) (seq c l) ≠ 0 := Nat.succ_ne_zero _
      have e : tick b (v s) (i+0) (link (seq c (x::l)) (d z)) =
          link (seq c l) (d (step s z x)) := by
        rw [tick,first_link,seq,if_neg ne,rest_link]
        exact congrArg (link (seq c l)) (hb (s,z,x,l,i))
      rw [e]
      exact ih l _ _ (by simpa using le)

theorem fold_left {l : S → List α} {z : S → β}
    (step : S → β → α → β)
    (hl : Can v (fun s => seq c (l s))) (hz : Can v (fun s => d (z s)))
    (hs : ∀ {T : Type} {w : T → Regs} (π : T → S) (a : T → β) (x : T → α),
      Ext v w π → Can w (fun t => d (a t)) → Can w (fun t => c (x t)) →
      Can w (fun t => d (step (π t) (a t) (x t)))) :
    Can v (fun s => d ((l s).foldl (step s) (z s))) := by
  have ext : Ext v (packed v c d) Prod.fst := by
    rintro u ⟨f,h,e⟩
    exact ⟨_,h.shift,fun t => e t.1⟩
  have h : Can (packed v c d) (fun t =>
      link (link (c t.2.2.1) (seq c t.2.2.2.1)) (d t.2.1)) :=
    ⟨_,Prim.arg 0,fun _ => rfl⟩
  obtain ⟨b,pb,hb⟩ := hs Prod.fst (fun t => t.2.1) (fun t => t.2.2.1) ext h.right h.left.left
  obtain ⟨fl,pl,el⟩ := hl
  obtain ⟨fz,pz,ez⟩ := hz
  refine ⟨_,(Prim.recN (tick b) pl (pl.pair pz) (tick_prim pb)).snd,?_⟩
  intro s
  have run := run_fold step hb s (l s) (z s) 0 _ (length_le c (l s))
  simp only [Nat.zero_add] at run
  rw [el,ez,run,rest_link]

end FrontierResearch.Counter.Coding
