import FrontierResearch.Fan.Order

/-! Synchronized substitution with the new interpretation. Unlike the finite
schedule proof there is no translation of node atoms to finite types. -/
namespace FrontierResearch.Cube.Fan
open Classical

def Models (E : Theory) (L : World) :=
  ∀ ⦃x y⦄, (x,y) ∈ E → Leq L x y ∧ Leq L y x

theorem Models.equal (valid : Models E L) (e : Equal E a b) :
    Leq L a b ∧ Leq L b a := by
  induction e with
  | given h => exact valid h
  | refl => exact ⟨.refl,.refl⟩
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact ⟨h.1.trans k.1,k.2.trans h.2⟩
  | arr _ _ h k => exact ⟨h.2.arr k.1,h.1.arr k.2⟩
  | meet _ _ h k => exact ⟨h.1.meet k.1,h.2.meet k.2⟩

abbrev AtColumn (L : World) (m : Term) (f : Col) := Holds L f m

theorem cast_at (h : Force (AtColumn L m) S U (const a))
    (e : Leq L a b) : Force (AtColumn L m) S U (const b) := by
  intro f p k
  let g := mix U (const a) f
  have q : On U g (const a) := fun _ u => inside _ _ _ u
  have z : AtColumn L m g := by
    apply h g q
    intro y t s
    exact k y (fun r u => (outside _ _ _ u).symm.trans (t r u)) s
  exact e U q p (fun _ u => outside _ _ _ u) z

theorem pair_at (h : ∀ W, Force (AtColumn L m) S W (const a))
    (k : ∀ W, Force (AtColumn L m) S W (const b)) :
    Force (AtColumn L m) S U (const (.meet a b)) := by
  intro f u test
  apply split_meet (U := U) (X := const a) (Y := const b)
    (fun r p => u r p)
  intro V
  let t := mix V (const a) (const b)
  have j : Join U (inter U V) (diff U V) :=
    ⟨fun _ => ⟨fun p => (Classical.em _).elim (fun z => .inl ⟨p,z⟩) (fun z => .inr ⟨p,z⟩),
      fun z => z.elim And.left And.left⟩,fun _ p q => q.2 p.2⟩
  have good : Force (AtColumn L m) S U t := Force.join j
    ((h _).congr (fun _ p => (inside _ _ _ p.2).symm) (fun _ _ => rfl))
    ((k _).congr (fun _ p => (outside _ _ _ p.2).symm) (fun _ _ => rfl))
  have z := good (mix U t f) (fun _ p => inside _ _ _ p)
    (fun g e => test g (fun r p => (outside _ _ _ p).symm.trans (e r p)))
  exact z

theorem restore_rules (ok : Models E L) (z : Close E P t) (m : Term) (U : Region) :
    Force (AtColumn L m) (fun _ => P) U (const t) := by
  induction z generalizing U with
  | seed h =>
    intro f e k
    exact k f (fun _ _ => rfl) (fun r p => (e r p).symm ▸ h)
  | pair _ _ l r => exact pair_at l r
  | left _ ih => exact cast_at (ih U) (.proj (.left .same))
  | right _ ih => exact cast_at (ih U) (.proj (.right .same))
  | conv _ e ih => exact cast_at (ih U) (ok.equal e).1

theorem lift_final {P : Field (Ty → Prop)} {t : Col} (ok : Models E L)
    (z : ∀ r, Close E (P r) (t r))
    (k : ∀ f : Col, (∀ r, P r (f r)) → AtColumn L m f) : AtColumn L m t := by
  obtain ⟨n,h⟩ := (zip Prod.mk P t).bounded
  let Good := fun U => Force (AtColumn L m) P.val U t
  have g : Good allRows := by
    apply assemble (P := Good) _ n (fun _ _ _ => Force.join)
    intro r
    have e (s) (p : inter allRows (cell n r) s) := Prod.mk.inj (h (r := r) p.2)
    exact (restore_rules ok (z r) m _).congr (fun s p => (e s p).2) (fun s p => (e s p).1)
  exact g t (fun _ _ => rfl) (fun f _ p => k f (fun r => p r trivial))

def Matches (L : World) (s : Nat → Term) (G : Field Ctx) :=
  ∀ i, AtColumn L (s i) (G.map (fun g => g i))

theorem Matches.extend_env (env : Matches L s G) (a : Col)
    (hu : AtColumn L u a) (ρ : Nat → Nat) :
    Matches L (extend s ρ u) (zip push a G) := by
  intro i
  cases i with
  | zero => exact hu
  | succ i => exact (denote L _).renamed (env i) ρ

/-- Induct on common syntax. The domain of an application, the last
rule, and even the entire context may vary with the row. -/
theorem fundamental (ok : Models E L) {G : Field Ctx} {T : Col}
    (h : ∀ r, Has E (G r) m (T r)) (env : Matches L s G) :
    AtColumn L (subst s m) T := by
  induction m generalizing G T s with
  | var i =>
    let P := G.map (fun g t => t = g i)
    apply lift_final (P := P) ok (fun r => (h r).view)
    intro f a
    have e : f = G.map (fun g => g i) := Field.ext a
    rw [e]; exact env i
  | app m u im iu =>
    let P := G.map (fun g b => ∃ a, Has E g m (.arr a b) ∧ Has E g u a)
    apply lift_final (P := P) ok (fun r => (h r).view)
    intro f a
    obtain ⟨x,k⟩ := (zip Prod.mk G f).choose
      (fun p t => Has E p.1 m (.arr t p.2) ∧ Has E p.1 u t) a
    have hf := im (T := arr x f) (fun r => (k r).1) env
    have hu := iu (T := x) (fun r => (k r).2) env
    exact application ((holds_arr (a := x) (b := f)).mp hf) hu
  | lam b ih =>
    let P := G.map (fun g (t : Ty) => ∃ a c, t = .arr a c ∧ Has E (push a g) b c)
    apply lift_final (P := P) ok (fun r => (h r).view)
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
    apply (holds_arr (a := x) (b := y)).mpr
    apply abstraction
    intro ρ u hu
    exact ih (G := zip push x G) (T := y) (fun r => (k r).2) (env.extend_env x hu ρ)

theorem Models.safe (ok : Models E L) : FiniteSafe E := by
  apply (finite_iff E).mpr
  intro g m a t
  have z := fundamental ok (G := const g) (T := const a) (fun _ => t)
    (s := Term.var) (fun i => (denote L _).variable i)
  rw [subst_var] at z
  exact (denote L _).strong z

end FrontierResearch.Cube.Fan
