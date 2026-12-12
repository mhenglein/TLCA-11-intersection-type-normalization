import FrontierResearch.Sound

/-! A self-reference under an arrow need not allow a loop. Use inclusion in
the first coordinate and reverse inclusion in the second. -/
namespace FrontierResearch

def Sub (a b : Candidate) : Prop := ∀ ⦃m⦄, a.holds m → b.holds m

theorem Sub.antisymm {a b : Candidate} (l : Sub a b) (r : Sub b a) : a = b := by
  have h : a.holds = b.holds := funext fun _ => propext ⟨fun h => l h, fun h => r h⟩
  cases a; cases b
  cases h
  rfl

theorem arrow_mono (domain : Sub c a) (range : Sub b d) :
    Sub (arrow a b) (arrow c d) :=
  fun _ h => ⟨h.1, fun r u hu => range (h.2 r u (domain hu))⟩

/-- Include the top candidate to make the empty intersection well defined. -/
def glb (P : Candidate → Prop) : Candidate :=
  intersect (α := {x : Candidate // P x ∨ x = base}) ⟨base, .inr rfl⟩ Subtype.val

theorem glb_le (P : Candidate → Prop) {a} (ha : P a) : Sub (glb P) a :=
  fun _ h => h ⟨a, .inl ha⟩

theorem le_glb (P : Candidate → Prop) {a} (h : ∀ b, P b → Sub a b) : Sub a (glb P) := by
  intro m hm x
  rcases x with ⟨b, hb | rfl⟩
  · exact h b hb hm
  · exact a.strong hm

def lub (P : Candidate → Prop) : Candidate := glb (fun b => ∀ a, P a → Sub a b)

theorem le_lub (P : Candidate → Prop) {a} (ha : P a) : Sub a (lub P) :=
  le_glb _ (fun _ h => h a ha)

theorem lub_le (P : Candidate → Prop) {a} (h : ∀ b, P b → Sub b a) : Sub (lub P) a :=
  glb_le _ h

namespace Mixed
abbrev Pair := Candidate × Candidate
def Below (p q : Pair) := Sub p.1 q.1 ∧ Sub q.2 p.2
def swap (p : Pair) : Pair := (p.2, p.1)
def F (p : Pair) : Pair := (arrow p.2 p.1, arrow p.1 p.2)

theorem mono (h : Below p q) : Below (F p) (F q) :=
  ⟨arrow_mono h.2 h.1, arrow_mono h.1 h.2⟩

def Pre (p : Pair) := Below (F p) p
def least : Pair :=
  (glb (fun a => ∃ b, Pre (a,b)), lub (fun b => ∃ a, Pre (a,b)))

theorem lower {p} (hp : Pre p) : Below least p :=
  ⟨glb_le _ ⟨p.2,hp⟩, le_lub _ ⟨p.1,hp⟩⟩

theorem greatest {p} (h : ∀ q, Pre q → Below p q) : Below p least :=
  ⟨le_glb _ (fun a ⟨b, hab⟩ => (h (a,b) hab).1),
   lub_le _ (fun b ⟨a, hab⟩ => (h (a,b) hab).2)⟩

theorem fixed : F least = least := by
  have down : Pre least := by
    apply greatest
    intro q hq
    have h := mono (lower hq)
    exact ⟨fun _ x => hq.1 (h.1 x), fun _ x => h.2 (hq.2 x)⟩
  have up := lower (p := F least) (mono down)
  exact Prod.ext (down.1.antisymm up.1) (up.2.antisymm down.2)

/-- Swapping is order reversing and commutes with F. Hence A ⊆ B. -/
theorem nested : Sub least.1 least.2 := by
  have h : Pre (swap least) := by
    change Below (swap (F least)) (swap least)
    rw [fixed]
    exact ⟨fun _ t => t, fun _ t => t⟩
  exact (lower h).1

theorem absorb : least.1 = cap (arrow least.2 least.1) (arrow least.1 least.1) := by
  have fst : arrow least.2 least.1 = least.1 := congrArg Prod.fst fixed
  have extra := arrow_mono nested (b := least.1) (d := least.1) (fun _ h => h)
  rw [fst] at extra ⊢
  exact Sub.antisymm (fun _ h => ⟨h,extra h⟩) (fun _ h => h.1)

end Mixed

/-- The printed a₁ and a₂ are atoms 0 and 1 respectively. -/
def printed : Theory :=
  let a := Ty.atom 0
  let b := Ty.atom 1
  [(a, .meet (.arr b a) (.arr a a)), (b, .arr a b)]

def valuation (i : Nat) := if i = 0 then Mixed.least.1 else Mixed.least.2

theorem printed_model : Models printed valuation := by
  intro a b h
  simp only [printed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Mixed.absorb
  · exact (congrArg Prod.snd Mixed.fixed).symm

theorem printed_safe : Safe printed := printed_model.safe

end FrontierResearch
