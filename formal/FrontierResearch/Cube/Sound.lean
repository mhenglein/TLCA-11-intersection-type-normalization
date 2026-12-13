import FrontierResearch.Cube.Lift

namespace FrontierResearch.Cube

theorem Field.choose (f : Field α) (P : α → β → Prop)
    (h : ∀ r, ∃ b, P (f r) b) : ∃ g : Field β, ∀ r, P (f r) (g r) := by
  classical
  let b (x : α) := if e : ∃ y, P x y then Classical.choose e
    else Classical.choose (h (fun _ => false))
  refine ⟨f.map b,fun r => ?_⟩
  change P _ (b (f r))
  unfold b
  rw [dif_pos (h r)]
  exact Classical.choose_spec _

/-- A single substitution must realize every row, including below a binder. -/
def RealizesColumn (D : Col → Candidate) (s : Nat → Term) (G : Field Ctx) :=
  ∀ i, (D (G.map (fun g => g i))).holds (s i)

theorem extendColumn (D : Col → Candidate) (env : RealizesColumn D s G) (a : Col)
    (hu : (D a).holds u) (ρ : Nat → Nat) :
    RealizesColumn D (extend s ρ u) (zip push a G) := by
  intro i
  cases i with
  | zero => exact hu
  | succ i => exact (D _).renamed (env i) ρ

/-- Both interpretations use this induction on the same term in every row.
Each must first prove its own literal arrow law and restoration of final
pairing, projection and conversion rules in arbitrary surroundings. -/
theorem column_substitution (D : Col → Candidate)
    (literalArrow : ∀ {a b : Col} {m}, (D (arr a b)).holds m ↔ (arrow (D a) (D b)).holds m)
    (restore : ∀ {P : Field (Ty → Prop)} {t : Col} {v},
      (∀ r, Close E (P r) (t r)) →
      (∀ f : Col, (∀ r, P r (f r)) → (D f).holds v) → (D t).holds v)
    {G : Field Ctx} {T : Col} (h : ∀ r, Has E (G r) m (T r))
    (env : RealizesColumn D s G) : (D T).holds (subst s m) := by
  induction m generalizing G T s with
  | var i =>
    let P := G.map (fun g t => t = g i)
    apply restore (P := P) (fun r => (h r).view)
    intro f a
    have e : f = G.map (fun g => g i) := Field.ext a
    rw [e]; exact env i
  | app m u im iu =>
    let P := G.map (fun g b => ∃ a, Has E g m (.arr a b) ∧ Has E g u a)
    apply restore (P := P) (fun r => (h r).view)
    intro f a
    obtain ⟨x,k⟩ := (zip Prod.mk G f).choose
      (fun p t => Has E p.1 m (.arr t p.2) ∧ Has E p.1 u t) a
    have hf := im (T := arr x f) (fun r => (k r).1) env
    have hu := iu (T := x) (fun r => (k r).2) env
    exact application ((literalArrow (a := x) (b := f)).mp hf) hu
  | lam b ih =>
    let P := G.map (fun g (t : Ty) => ∃ a c, t = .arr a c ∧ Has E (push a g) b c)
    apply restore (P := P) (fun r => (h r).view)
    intro f a
    obtain ⟨ac,k⟩ := (zip Prod.mk G f).choose
      (fun p (d : Ty × Ty) => p.2 = .arr d.1 d.2 ∧ Has E (push d.1 p.1) b d.2) (by
        intro r
        obtain ⟨x,y,e,z⟩ := a r
        exact ⟨(x,y),e,z⟩)
    let x := ac.map Prod.fst
    let y := ac.map Prod.snd
    have eq : f = arr x y := Field.ext fun r => (k r).1
    rw [eq]
    apply (literalArrow (a := x) (b := y)).mpr
    apply abstraction
    intro ρ u hu
    exact ih (G := zip push x G) (T := y) (fun r => (k r).2) (extendColumn D env x hu ρ)

def Realize (L : Schedule) (v : Nat → Ty) (s : Nat → Term) (G : Field Ctx) :=
  RealizesColumn (fun a => interp L (a.map (tr v))) s G

theorem Realize.extend_env (env : Realize L v s G) (a : Col)
    (hu : Read L v u a) (ρ : Nat → Nat) :
    Realize L v (extend s ρ u) (zip push a G) :=
  extendColumn _ env a hu ρ

theorem simultaneous (ok : Sound E L v) {G : Field Ctx} {T : Col}
    (h : ∀ r, Has E (G r) m (T r)) (env : Realize L v s G) :
    Read L v (subst s m) T :=
  column_substitution (fun a => interp L (a.map (tr v)))
    (fun {a b _} => sat_arr (a := a.map (tr v)) (b := b.map (tr v)))
    (fun z k => across ok z k) h env

theorem Sound.safe (ok : Sound E L v) : FiniteSafe E := by
  apply (finite_iff E).mpr
  intro g m a t
  have z := simultaneous ok (G := const g) (T := const a) (fun _ => t)
    (s := Term.var) (fun i => (interp L _).variable i)
  rw [subst_var] at z
  exact (interp L _).strong z

end FrontierResearch.Cube
