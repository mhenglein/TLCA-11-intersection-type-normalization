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
  RealizesColumn (denote L) s G

theorem Matches.extend_env (env : Matches L s G) (a : Col)
    (hu : AtColumn L u a) (ρ : Nat → Nat) :
    Matches L (extend s ρ u) (zip push a G) :=
  extendColumn _ env a hu ρ

theorem fundamental (ok : Models E L) {G : Field Ctx} {T : Col}
    (h : ∀ r, Has E (G r) m (T r)) (env : Matches L s G) :
    AtColumn L (subst s m) T :=
  column_substitution (denote L) holds_arr (fun z k => lift_final ok z k) h env

theorem Models.safe (ok : Models E L) : FiniteSafe E := by
  apply (finite_iff E).mpr
  intro g m a t
  have z := fundamental ok (G := const g) (T := const a) (fun _ => t)
    (s := Term.var) (fun i => (denote L _).variable i)
  rw [subst_var] at z
  exact (denote L _).strong z

end FrontierResearch.Cube.Fan
