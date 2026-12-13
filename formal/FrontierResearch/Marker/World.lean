import FrontierResearch.Marker.Real

/-! A world labels free indices. Renamings can duplicate ordinary names or
probes, but must preserve their labels. A realization may interpret each
occurrence index independently, even when the labels agree. -/
namespace FrontierResearch.Marker

inductive Name where
  | plain (i : Nat)
  | slot (x : Trace.Slot)

abbrev World := Nat → Name
abbrev Pred := World → Term → Prop

def shift (w : World) (x : Name) : World
  | 0 => x
  | i+1 => w i

def Map (w v : World) (r : Nat → Nat) := ∀ i, v (r i) = w i

theorem Map.shifted (w : World) (x : Name) : Map w (shift w x) Nat.succ := fun _ => rfl

theorem Map.extend (h : Map w v r) (x : Name) :
    Map (shift w x) (shift v x) (upRen r) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

def Matches (u : Term) : Name → Prop
  | .plain i => u = .var i
  | .slot x => Real (Trace.actual x) u

def Fits (w : World) (s : Nat → Term) := ∀ i, Matches (s i) (w i)

def Point (P : Term → Prop) : Pred := fun w m => ∀ s, Fits w s → P (subst s m)
def Robust := Point Strong

theorem Fits.pull (hs : Fits v s) (hr : Map w v r) : Fits w (fun i => s (r i)) := by
  intro i
  rw [← hr i]
  exact hs _

theorem Point.ren {P : Term → Prop} (h : Point P w m) (hr : Map w v r) :
    Point P v (rename r m) := by
  intro s hs
  rw [subst_rename]
  exact h _ (hs.pull hr)

def snoc (u : Term) (s : Nat → Term) : Nat → Term
  | 0 => u
  | i+1 => s i

theorem Fits.push (h : Fits w s) (hu : Matches u x) : Fits (shift w x) (snoc u s) := by
  intro i
  cases i with
  | zero => exact hu
  | succ i => exact h i

theorem realize_push (s : Nat → Term) (m u : Term) :
    subst (snoc u s) (rename Nat.succ m) = subst s m := by rw [subst_rename]; rfl

theorem rename_twice (m : Term) (r t : Nat → Nat) :
    rename t (rename r m) = rename (fun i => t (r i)) m := by
  rw [← subst_vars,subst_rename,subst_vars]

def Arrow (P Q : Pred) : Pred := fun w f =>
  ∀ ⦃v r⦄, Map w v r → ∀ ⦃u⦄, P v u → Q v (.app (rename r f) u)

theorem Arrow.apply (h : Arrow P Q w f) (arg : P w u) : Q w (.app f u) := by
  simpa only [rename_id] using h (r := id) (v := w) (fun _ => rfl) arg

theorem Arrow.ren (h : Arrow P Q w f) (hr : Map w v r) : Arrow P Q v (rename r f) := by
  intro z t ht u hu
  rw [rename_twice]
  exact h (r := fun i => t (r i)) (fun i => (ht _).trans (hr i)) hu

/-- Add room for a copy of any ordinary argument with arbitrary free names. -/
def enlarge (w : World) : World := fun i =>
  if i%2 = 0 then w (i/2) else .plain (i/2)

theorem enlarge_map (w : World) : Map w (enlarge w) (fun i => 2*i) := by
  intro i
  simp [enlarge]

theorem enlarge_plain (w : World) (i : Nat) : enlarge w (2*i+1) = .plain i := by
  simp only [enlarge,if_neg (show ¬ (2*i+1)%2 = 0 by omega),show (2*i+1)/2 = i by omega]

theorem copy (w : World) {P : Term → Prop} (h : P m) :
    Point P (enlarge w) (rename (fun i => 2*i+1) m) := by
  intro s hs
  have e : (fun i => s (2*i+1)) = Term.var := by
    funext i
    have k := hs (2*i+1)
    rw [enlarge_plain] at k
    exact k
  rw [subst_rename,e,subst_var]
  exact h

def enlarged (s : Nat → Term) : Nat → Term := fun i =>
  if i%2 = 0 then s (i/2) else .var (i/2)

theorem Fits.enlarged (hs : Fits w s) : Fits (enlarge w) (Marker.enlarged s) := by
  intro i
  simp only [Marker.enlarged,enlarge]
  split
  · exact hs _
  · rfl

theorem point_arrow {P Q : Term → Prop} :
    Arrow (Point P) (Point Q) w m ↔ Point (fun f => ∀ u, P u → Q (.app f u)) w m := by
  constructor
  · intro h s hs u hu
    have k := h (enlarge_map w) (copy w hu) _ hs.enlarged
    have e : (fun i => enlarged s (2*i)) = s := by funext i; simp [enlarged]
    have o : (fun i => enlarged s (2*i+1)) = Term.var := by
      funext i
      simp only [enlarged,if_neg (show ¬ (2*i+1)%2 = 0 by omega),show (2*i+1)/2 = i by omega]
    simpa only [subst,subst_rename,e,o,subst_var] using k
  · intro h v r hr u hu s hs
    rw [subst,subst_rename]
    exact h _ (hs.pull hr) _ (hu s hs)

end FrontierResearch.Marker
