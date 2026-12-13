import FrontierResearch.Numerical.Print

namespace FrontierResearch.Numerical
open Counter Counter.Coding

/-- Even an arbitrary context number denotes a total environment. -/
def env (x : Nat) : Ctx := fun j => decode (grab x j)

theorem extend_env (a g : Nat) : env (link a g) = push (decode a) (env g) := by
  funext j
  cases j with
  | zero => simp [env,push,grab_zero]
  | succ j => simp [env,push,grab_link]

theorem grabbed (c : α → Nat) (xs : List α) (j) :
    grab (seq c xs) j = 0 ∨ ∃ x ∈ xs, grab (seq c xs) j = c x := by
  induction xs generalizing j with
  | nil => exact .inl (grab_empty j)
  | cons x xs ih =>
    cases j with
    | zero => exact .inr ⟨x,List.mem_cons_self,first_link _ _⟩
    | succ j =>
      rw [seq,grab_link]
      rcases ih j with eq|⟨y,m,e⟩
      · exact .inl eq
      · exact .inr ⟨y,List.mem_cons_of_mem _ m,e⟩

theorem equation (E : Theory) (j) :
    Equal E (decode (first (grab (theory E) j))) (decode (rest (grab (theory E) j))) := by
  unfold theory
  rcases grabbed (fun x : Ty × Ty => link (ty x.1) (ty x.2)) E j with e|⟨⟨a,b⟩,h,e⟩
  · rw [e]; exact .refl _
  · simp only [e,first_link,rest_link,decode_ty]
    exact .given h

def Means (e r : Nat) : Prop :=
  let b := rest r
  let i := first r
  if i = 1 then ∃ t, b = ty t
  else if i = 2 then ∃ t u, first b = ty t ∧ rest b = ty u
  else if i = 3 then ∃ E, b = theory E
  else if i = 4 then ∀ E, e = theory E → Equal E (decode (first b)) (decode (rest b))
  else if i = 5 then ∀ E, e = theory E →
    ∃ m, first (rest b) = tm m ∧ Has E (env (first b)) m (decode (rest (rest b)))
  else if i = 6 then ∀ E, e = theory E → ∃ m, b = tm m ∧ Typed E m
  else r = 0

theorem means_zero (e) : Means e 0 := by
  simp [Means,show first 0 = 0 by rfl]

theorem means_type : Means e (okType a) ↔ ∃ t, a = ty t := by simp [Means,okType]
theorem means_pair : Means e (okPair a b) ↔ ∃ t u, a = ty t ∧ b = ty u := by simp [Means,okPair]
theorem means_list : Means e (okList x) ↔ ∃ E, x = theory E := by simp [Means,okList]
theorem means_eq : Means e (eqn a b) ↔
    ∀ E, e = theory E → Equal E (decode a) (decode b) := by simp [Means,eqn]
theorem means_typing : Means e (typing g m a) ↔
    ∀ E, e = theory E → ∃ t, m = tm t ∧ Has E (env g) t (decode a) := by simp [Means,typing]
theorem means_subject : Means e (subject m) ↔
    ∀ E, e = theory E → ∃ t, m = tm t ∧ Typed E t := by simp [Means,subject]

def Works (e c : Nat) :=
  Means e (first (rest c)) → Means e (rest (rest c)) → Means e (first c)

theorem works_clause : Works e (clause r p q) ↔ (Means e p → Means e q → Means e r) := by
  simp [Works,clause]

private theorem iteInduction {p : Prop} [Decidable p] (a : Works e x) (b : Works e y) :
    Works e (if p then x else y) := by split <;> assumption

theorem rules_work (e j g m u a b : Nat) : Works e (rule e j g m u a b) := by
  unfold rule
  -- Discharge the 20 branches in reverse order, then the default.
  iterate 20 (focus refine iteInduction ?_ ?_; rotate_left 1)
  rotate_left 1
  all_goals simp only [works_clause,means_type,means_pair,means_list,means_eq,means_typing,
    means_subject,decode_fn,decode_cap,extend_env]
  · intro p _ E k
    obtain ⟨x,rfl,h⟩ := p E k
    exact ⟨x,rfl,_,_,h⟩
  · intro p q E k
    obtain ⟨x,rfl,h⟩ := p E k
    exact ⟨x,rfl,.conv h (q E k)⟩
  · intro p _ E k
    obtain ⟨x,rfl,h⟩ := p E k
    exact ⟨x,rfl,.right h⟩
  · intro p _ E k
    obtain ⟨x,rfl,h⟩ := p E k
    exact ⟨x,rfl,.left h⟩
  · intro p q E k
    obtain ⟨x,rfl,h⟩ := p E k
    obtain ⟨y,eq,w⟩ := q E k
    obtain rfl := tm_inj x y eq
    exact ⟨x,rfl,.pair h w⟩
  · intro p q E k
    obtain ⟨x,rfl,h⟩ := p E k
    obtain ⟨y,rfl,w⟩ := q E k
    exact ⟨.app x y,rfl,.app h w⟩
  · intro p _ E k
    obtain ⟨x,rfl,h⟩ := p E k
    exact ⟨.lam x,rfl,.lam h⟩
  · exact fun _ _ _ _ => ⟨.var m,rfl,.var _ _⟩
  · exact fun p q E k => .meet (p E k) (q E k)
  · exact fun p q E k => .arr (p E k) (q E k)
  · exact fun p q E k => .trans (p E k) (q E k)
  · exact fun p _ E k => .symm (p E k)
  · exact fun _ _ _ _ => .refl _
  · rintro _ _ E rfl; exact equation _ _
  · rintro ⟨s,t,rfl,rfl⟩ ⟨E,rfl⟩; exact ⟨(s,t)::E,rfl⟩
  · exact fun _ _ => ⟨[],rfl⟩
  · rintro ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨s,t,rfl,rfl⟩
  · rintro ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨.meet s t,rfl⟩
  · rintro ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨.arr s t,rfl⟩
  · exact fun _ _ => ⟨.atom a,rfl⟩
  · exact fun h _ => h

theorem read_back (h : Proved operation e r) : Means e r := by
  induction h with
  | base => exact means_zero e
  | step i k _ _ a b =>
    have good : Works e (operation e i) := rules_work e
      (first i) (first (rest i)) (first (rest (rest i))) (first (rest (rest (rest i))))
      (first (rest (rest (rest (rest i))))) (rest (rest (rest (rest (rest i)))))
    rw [k] at good
    have good := (works_clause (r := _) (p := _) (q := _)).mp good
    exact good a b

theorem list_iff (x) : Proved operation 0 (okList x) ↔ ∃ E, x = theory E := by
  refine ⟨fun a => means_list.mp (read_back a),?_⟩
  rintro ⟨E,rfl⟩
  exact print_list _

attribute [local irreducible] clause link eqn typing okList okPair okType subject

theorem subject_iff (E : Theory) (m : Nat) :
    Proved operation (theory E) (subject m) ↔ ∃ t, m = tm t ∧ Typed E t := by
  refine ⟨fun h => (means_subject (e := theory E) (m := m)).mp (read_back h) E rfl,?_⟩
  rintro ⟨t,rfl,h⟩
  exact print_subject (E := E) (m := t) h

end FrontierResearch.Numerical
