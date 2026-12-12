import FrontierResearch.Rules

/-! Operations on sets of types. Each table maps a context to a set of result
types. All four operations below refer solely to types and the equations. -/
namespace FrontierResearch

abbrev Table := Ctx → Ty → Prop

inductive Close (E : Theory) (S : Ty → Prop) : Ty → Prop where
  | seed : S a → Close E S a
  | pair : Close E S a → Close E S b → Close E S (.meet a b)
  | left : Close E S (.meet a b) → Close E S a
  | right : Close E S (.meet a b) → Close E S b
  | conv : Close E S a → Equal E a b → Close E S b

def project (E : Theory) (i : Nat) : Table :=
  fun g => Close E (fun a => a = g i)

def curry (E : Theory) (X : Table) : Table :=
  fun g => Close E (fun t => ∃ a b, t = .arr a b ∧ X (push a g) b)

def product (E : Theory) (X Y : Table) : Table :=
  fun g => Close E (fun b => ∃ a, X g (.arr a b) ∧ Y g a)

def contact (X Y : Table) : Prop := ∃ g a b, X g (.arr a b) ∧ Y g a

theorem Close.origin (z : Close E S t) : ∃ a, S a := by
  induction z with
  | seed h => exact ⟨_,h⟩
  | pair _ _ ih _ | left _ ih | right _ ih | conv _ _ ih => exact ih

theorem Close.map (z : Close E S t) (k : ∀ a, S a → T a) : Close E T t := by
  induction z with
  | seed h => exact .seed (k _ h)
  | pair _ _ ih ik => exact .pair ih ik
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | conv _ p ih => exact .conv ih p

def table (E : Theory) (m : Term) : Table := fun g a => Has E g m a

private def initial (E : Theory) (g : Ctx) : Term → Ty → Prop
  | .var i, a => a = g i
  | .lam b, t => ∃ a c, t = .arr a c ∧ Has E (push a g) b c
  | .app f u, b => ∃ a, Has E g f (.arr a b) ∧ Has E g u a

theorem Has.view (t : Has E g m a) : Close E (initial E g m) a := by
  induction t with
  | var => exact .seed rfl
  | lam t => exact .seed ⟨_,_,rfl,t⟩
  | app f u => exact .seed ⟨_,f,u⟩
  | pair _ _ ih ik => exact .pair ih ik
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | conv _ p ih => exact .conv ih p

private theorem build (z : Close E (initial E g m) a) : Has E g m a := by
  induction z with
  | seed h =>
    cases m with
    | var i => cases (show _ = g i from h); exact .var _ _
    | lam b =>
      obtain ⟨_,_,rfl,hb⟩ := h
      exact .lam hb
    | app f u =>
      obtain ⟨_,hf,hu⟩ := h
      exact .app hf hu
  | pair _ _ ih ik => exact .pair ih ik
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | conv _ p ih => exact .conv ih p

theorem table_var (E i) : table E (.var i) = project E i :=
  funext fun _ => funext fun _ => propext ⟨Has.view,build (m := .var i)⟩

theorem table_lam (E m) : table E (.lam m) = curry E (table E m) :=
  funext fun _ => funext fun _ => propext ⟨Has.view,build (m := .lam m)⟩

theorem table_app (E f u) : table E (.app f u) = product E (table E f) (table E u) :=
  funext fun _ => funext fun _ => propext ⟨Has.view,build (m := .app f u)⟩

def Typed (E : Theory) (m : Term) := ∃ g a, Has E g m a

theorem Has.inputs (h : Has E g (.app f u) c) :
    ∃ a b, Has E g f (.arr a b) ∧ Has E g u a := by
  obtain ⟨b,a,hf,hu⟩ := h.view.origin
  exact ⟨a,b,hf,hu⟩

theorem contact_iff (E f u) : contact (table E f) (table E u) ↔ Typed E (.app f u) := by
  constructor
  · rintro ⟨g,a,b,hf,hu⟩
    exact ⟨g,b,.app hf hu⟩
  · rintro ⟨g,b,t⟩
    exact ⟨g,t.inputs⟩

theorem Has.app_change (h : Has E g (.app f u) c)
    (k : ∀ t, Has E g f t → Has E g p t) : Has E g (.app p u) c := by
  apply build
  apply h.view.map
  rintro b ⟨a,hf,hu⟩
  exact ⟨a,k _ hf,hu⟩

end FrontierResearch
