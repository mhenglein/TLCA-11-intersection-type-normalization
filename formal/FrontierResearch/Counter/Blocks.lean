import FrontierResearch.Counter.Machine

namespace FrontierResearch.Counter.Blocks

def Inside (a b : Nat) (A : Program) := ∀ e ∈ A, a ≤ e.1 ∧ e.1 < b

def At (P : Program) (a b : Nat) (A : Program) :=
  ∀ e : Edge, a ≤ e.1 → e.1 < b → (e ∈ P ↔ e ∈ A)

theorem join {a b d : Nat} {A B : Program}
    (x : Inside a b A) (y : Inside b d B) (ab : a ≤ b) (bd : b ≤ d) :
    Inside a d (A ++ B) ∧ ∀ P, At P a d (A ++ B) → At P a b A ∧ At P b d B := by
  constructor
  · intro e h
    rcases List.mem_append.mp h with h | h
    · have := x e h; omega
    · have := y e h; omega
  · intro P h
    constructor
    · intro e l r
      rw [h e l (by omega),List.mem_append,or_iff_left]
      intro k; have := y e k; omega
    · intro e l r
      rw [h e (by omega) r,List.mem_append,or_iff_right]
      intro k; have := x e k; omega

theorem single {a : Nat} (o : Op) (r q : Nat) :
    Inside a (a+1) [(a,o,r,q)] := by simp [Inside]

theorem next {P : Program} {a : Nat} {A : Program} (pos : 0 < a)
    (h : At P a (a+1) A) (s : Regs) : Runs P a s ↔
      ∃ o r q, (a,o,r,q) ∈ A ∧ enabled o (s r) ∧ Runs P q (update s o r) := by
  constructor
  · intro t
    cases t with
    | done => omega
    | step e g z => exact ⟨_,_,_,(h _ (Nat.le_refl _) (Nat.lt_succ_self _)).mp e,g,z⟩
  · rintro ⟨o,r,q,e,g,z⟩
    exact .step ((h _ (Nat.le_refl _) (Nat.lt_succ_self _)).mpr e) g z

/-- At any fresh positive location, in any surrounding program and with
any exit. The implementation can only touch a bounded register prefix. -/
def Real (f : Regs → Regs) :=
  (∃ m, ∀ s i, m ≤ i → f s i = s i) ∧
  ∃ w : Nat, 0 < w ∧ ∀ a q, 0 < a → ∃ A, Inside a (a+w) A ∧
    ∀ P, At P a (a+w) A → ∀ s, Runs P a s ↔ Runs P q (f s)

variable {f g : Regs → Regs}

theorem Real.thenDo (hf : Real f) (hg : Real g) : Real (fun s => g (f s)) := by
  obtain ⟨⟨i,hi⟩,m,hm,x⟩ := hf
  obtain ⟨⟨j,hj⟩,n,hn,y⟩ := hg
  refine ⟨⟨i+j,fun s k h => (hj (f s) k (by omega)).trans (hi s k (by omega))⟩,
    m+n,by omega,?_⟩
  intro a q p
  rw [← Nat.add_assoc]
  obtain ⟨A,ha,ea⟩ := x a (a+m) p
  obtain ⟨B,hb,eb⟩ := y (a+m) q (by omega)
  have jn := join ha hb (by omega) (by omega)
  refine ⟨A ++ B,jn.1,fun P k s => ?_⟩
  exact (ea _ (jn.2 P k).1 s).trans (eb _ (jn.2 P k).2 _)

def inc (r : Nat) (s : Regs) := put s r (s r + 1)
def clear (r : Nat) (s : Regs) := put s r 0

theorem addOne (r : Nat) : Real (inc r) := by
  refine ⟨⟨r+1,fun s i h => by simp [inc,put,show i ≠ r by omega]⟩,
    1,by decide,fun a q p => ⟨_,single .inc r q,?_⟩⟩
  intro P h s
  rw [next p h]
  constructor
  · rintro ⟨o,i,j,e,_,t⟩
    simp at e
    rcases e with ⟨rfl,rfl,rfl⟩; exact t
  · exact fun t => ⟨.inc,r,q,by simp,trivial,t⟩

theorem split {P : Program} {a r b q : Nat} (p : 0 < a)
    (h : At P a (a+1) [(a,.dec,r,b),(a,.zero,r,q)]) (s : Regs) :
    Runs P a s ↔ if s r = 0 then Runs P q s else Runs P b (put s r (s r - 1)) := by
  have same : update s .zero r = s := by
    funext i; by_cases e : i = r <;> simp [update,put,value,e]
  rw [next p h]
  constructor
  · rintro ⟨o,i,j,e,u,t⟩
    simp at e
    rcases e with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · rw [if_neg (Nat.ne_of_gt u)]; exact t
    · change s i = 0 at u; rw [if_pos u]; rwa [same] at t
  · split
    · intro t
      exact ⟨.zero,r,q,by simp,by assumption,by rw [same]; exact t⟩
    · intro t
      exact ⟨.dec,r,b,by simp,show 0 < s r by omega,t⟩

theorem reset (r : Nat) : Real (clear r) := by
  refine ⟨⟨r+1,fun s i h => by simp [clear,put,show i ≠ r by omega]⟩,1,by decide,
    fun a q p => ⟨[(a,.dec,r,a),(a,.zero,r,q)],by simp [Inside],?_⟩⟩
  intro P h s
  generalize e : s r = m
  induction m generalizing s with
  | zero =>
    have k : clear r s = s := by
      funext i; by_cases j : i = r <;> simp [clear,put,j,e]
    rw [split p h,e,if_pos rfl,k]
  | succ m ih =>
    rw [split p h,e,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      ih (put s r m) (by simp [put])]
    have k : clear r (put s r m) = clear r s := by
      funext i; by_cases j : i = r <;> simp [clear,put,j]
    rw [k]

end FrontierResearch.Counter.Blocks
