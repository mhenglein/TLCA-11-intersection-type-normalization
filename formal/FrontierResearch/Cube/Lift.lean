import FrontierResearch.Cube.Order

namespace FrontierResearch.Cube
open Classical

/-- If all choices of seeds work inside U, we may replace them by the
selected target, keeping arbitrary entries outside U. -/
def Force (ok : Col → Prop) (S : Row → Ty → Prop) (U : Region) (t : Col) :=
  ∀ f : Col, On U f t →
    (∀ g : Col, Off U f g → (∀ r, U r → S r (g r)) → ok g) → ok f

theorem Force.join (e : Join U V W) (h : Force ok S V t) (k : Force ok S W t) :
    Force ok S U t := by
  intro f p a
  apply h f (fun r q => p _ ((e.1 r).mpr (.inl q)))
  intro g b s
  apply k g (fun r q => (b _ (fun z => e.2 _ z q)).symm.trans (p _ ((e.1 r).mpr (.inr q))))
  intro x c l
  apply a x
  · intro r q
    exact (b r (fun v => q ((e.1 r).mpr (.inl v)))).trans
      (c r (fun w => q ((e.1 r).mpr (.inr w))))
  · intro r q
    rcases (e.1 r).mp q with z|z
    · rw [← c r (e.2 r z)]
      exact s r z
    · exact l r z

theorem Force.congr {S R : Row → Ty → Prop} (h : Force ok S U f)
    (e : On U f g) (d : ∀ r, U r → S r = R r) : Force ok R U g := by
  intro x k a
  apply h x (fun r p => (k r p).trans (e _ p).symm)
  intro y z b
  exact a y z (fun r p => (d r p) ▸ b r p)

def tr (v : Nat → Ty) : Ty → Ty
  | .atom i => v i
  | .arr a b => .arr (tr v a) (tr v b)
  | .meet a b => .meet (tr v a) (tr v b)

def Sound (E : Theory) (L : Schedule) (v : Nat → Ty) :=
  ∀ ⦃x y⦄, (x,y) ∈ E → Refines L (tr v x) (tr v y) ∧ Refines L (tr v y) (tr v x)

theorem Sound.equal (valid : Sound E L v) (e : Equal E a b) :
    Refines L (tr v a) (tr v b) ∧ Refines L (tr v b) (tr v a) := by
  induction e with
  | given h => exact valid h
  | refl => exact ⟨.refl,.refl⟩
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact ⟨h.1.trans k.1,k.2.trans h.2⟩
  | arr _ _ h k => exact ⟨h.2.arr k.1,h.1.arr k.2⟩
  | meet _ _ h k => exact ⟨h.1.meet k.1,h.2.meet k.2⟩

abbrev Read (L : Schedule) (v : Nat → Ty) (m : Term) (f : Col) := Sat L (f.map (tr v)) m

theorem Force.cast (h : Force (Read L v m) S U (const a))
    (e : Refines L (tr v a) (tr v b)) : Force (Read L v m) S U (const b) := by
  intro f p k
  let g := mix U (const a) f
  have q : On U g (const a) := fun _ u => inside _ _ _ u
  have z : Read L v m g := by
    apply h g q
    intro y t s
    exact k y (fun r u => (outside _ _ _ u).symm.trans (t r u)) s
  exact e U (fun r u => congrArg (tr v) (q r u)) (fun r u => congrArg (tr v) (p r u))
    (fun _ u => congrArg (tr v) (outside _ _ _ u)) z

theorem Force.pair (h : ∀ W, Force (Read L v m) S W (const a))
    (k : ∀ W, Force (Read L v m) S W (const b)) :
    Force (Read L v m) S U (const (.meet a b)) := by
  intro f u test
  apply choose_meet (U := U) (X := const (tr v a)) (Y := const (tr v b))
    (fun r p => congrArg (tr v) (u r p))
  intro V
  let t := mix V (const a) (const b)
  have j : Join U (inter U V) (diff U V) :=
    ⟨fun _ => ⟨fun p => (Classical.em _).elim (fun z => .inl ⟨p,z⟩) (fun z => .inr ⟨p,z⟩),
      fun z => z.elim And.left And.left⟩,fun _ p q => q.2 p.2⟩
  have good : Force (Read L v m) S U t := Force.join j
    ((h _).congr (fun _ p => (inside _ _ _ p.2).symm) (fun _ _ => rfl))
    ((k _).congr (fun _ p => (outside _ _ _ p.2).symm) (fun _ _ => rfl))
  have z := good (mix U t f) (fun _ p => inside _ _ _ p)
    (fun g e => test g (fun r p => (outside _ _ _ p).symm.trans (e r p)))
  have eq : (mix U t f).map (tr v) =
      mix U (mix V (const (tr v a)) (const (tr v b))) (f.map (tr v)) := by
    apply Field.ext
    intro r
    change tr v (mix U t f r) = _
    by_cases p : U r
    · rw [inside _ _ _ p,inside _ _ _ p]
      unfold t
      by_cases q : V r
      · rw [inside _ _ _ q,inside _ _ _ q]; rfl
      · rw [outside _ _ _ q,outside _ _ _ q]; rfl
    · rw [outside _ _ _ p,outside _ _ _ p]; rfl
  rwa [← eq]

theorem seeds (ok : Sound E L v) (z : Close E P t) (m : Term) (U : Region) :
    Force (Read L v m) (fun _ => P) U (const t) := by
  induction z generalizing U with
  | seed h =>
    intro f e k
    exact k f (fun _ _ => rfl) (fun r p => (e r p).symm ▸ h)
  | pair _ _ l r => exact Force.pair l r
  | left _ ih => exact (ih U).cast (.proj (.left .same))
  | right _ ih => exact (ih U).cast (.proj (.right .same))
  | conv _ e ih => exact (ih U).cast (ok.equal e).1

theorem across {P : Field (Ty → Prop)} {t : Col} (ok : Sound E L v)
    (z : ∀ r, Close E (P r) (t r))
    (k : ∀ f : Col, (∀ r, P r (f r)) → Read L v m f) : Read L v m t := by
  obtain ⟨n,h⟩ := (zip Prod.mk P t).bounded
  let Good := fun U => Force (Read L v m) P.val U t
  have g : Good allRows := by
    apply assemble (P := Good) _ n (fun _ _ _ => Force.join)
    intro r
    have e (s) (p : inter allRows (cell n r) s) := Prod.mk.inj (h (r := r) p.2)
    exact (seeds ok (z r) m _).congr (fun s p => (e s p).2) (fun s p => (e s p).1)
  exact g t (fun _ _ => rfl) (fun f _ p => k f (fun r => p r trivial))

end FrontierResearch.Cube
