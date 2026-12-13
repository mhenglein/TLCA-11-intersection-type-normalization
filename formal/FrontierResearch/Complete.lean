import FrontierResearch.Contexts
import FrontierResearch.Tables
import FrontierResearch.Sound

/-! Every strongly normalizing term has an ordinary intersection type.
No reduction closure of a theory with arbitrary equations is needed. -/
namespace FrontierResearch
namespace Ordinary

def Ready (m : Term) := ∀ n, Step m n → Typed [] n

/-- A head step can be undone at every type after supplying the erased
argument with one fixed typing. The rest of the context can still grow. -/
def Expands (m n : Term) := ∃ k, ∀ ⦃h a⦄, Refines [] h k → Has [] h n a → Has [] h m a

theorem Expands.liftApp (x : Expands m n) (u : Term) : Expands (.app m u) (.app n u) := by
  obtain ⟨k,h⟩ := x
  exact ⟨k, fun _ _ ref t => t.app_change (fun _ s => h ref s)⟩

theorem root (b : Term) (tu : Typed [] u) : Expands (.app (.lam b) u) (inst b u) := by
  obtain ⟨k,a,t⟩ := tu
  exact ⟨k,fun _ _ ref s => expand_head s (t.change ref)⟩

/-- Variable head, lambda, or contractible head with its trailing arguments. -/
inductive Shape : Term → Prop where
  | flexible : (∀ a, ∃ g, Has [] g m a) → Shape m
  | lam : Typed [] (.lam b) → Shape (.lam b)
  | head : Step m n → Expands m n → Shape m

theorem Shape.typed (s : Shape m) (r : Ready m) : Typed [] m := by
  cases s with
  | flexible h =>
    obtain ⟨g,t⟩ := h (.atom 0)
    exact ⟨g,_,t⟩
  | lam t => exact t
  | head st x =>
    obtain ⟨k,expand⟩ := x
    obtain ⟨g,a,t⟩ := r _ st
    exact ⟨merge k g,a,expand (merge_l _ _ _) (t.change (merge_r _ _ _))⟩

theorem shape (m : Term) (r : Ready m) : Shape m := by
  induction m with
  | var i => exact .flexible fun a => ⟨fun _ => a,.var _ _⟩
  | lam b ih =>
    have rb : Ready b := by
      intro n st
      obtain ⟨g,a,t⟩ := r _ (.lam st)
      obtain ⟨_,_,_,_,tb⟩ := t.view.origin
      exact ⟨_,_,tb⟩
    obtain ⟨g,a,t⟩ := (ih rb).typed rb
    have h : Has [] (push (g 0) (tailCtx g)) b a := by rw [push_tail]; exact t
    exact .lam ⟨_,_,.lam h⟩
  | app f u ih iu =>
    have rf : Ready f := by
      intro n st
      obtain ⟨g,a,t⟩ := r _ (.left st)
      obtain ⟨_,_,h,_⟩ := t.inputs
      exact ⟨_,_,h⟩
    have ru : Ready u := by
      intro n st
      obtain ⟨g,a,t⟩ := r _ (.right st)
      obtain ⟨_,_,_,h⟩ := t.inputs
      exact ⟨_,_,h⟩
    have tu := (iu ru).typed ru
    cases ih rf with
    | flexible h =>
      apply Shape.flexible
      intro b
      obtain ⟨g,a,t⟩ := tu
      obtain ⟨k,v⟩ := h (.arr a b)
      exact ⟨merge k g, .app (v.change (merge_l _ _ _)) (t.change (merge_r _ _ _))⟩
    | lam => exact .head (.beta _ _) (root _ tu)
    | head st x => exact .head (.left st) (x.liftApp _)

end Ordinary

theorem ordinary_complete (h : Strong m) : Typed [] m := by
  induction h with
  | intro m _ ih => exact (Ordinary.shape m ih).typed ih

theorem ordinary_iff (m : Term) : Typed [] m ↔ Strong m := by
  constructor
  · rintro ⟨_,_,t⟩; exact empty_safe t
  · exact ordinary_complete

/-- Safety says precisely that conversion adds no new typable terms.
The ordinary typing may have a different context and result type. -/
theorem safe_iff_no_new_terms (E : Theory) :
    FiniteSafe E ↔ ∀ m, Typed E m → Typed [] m := by
  rw [finite_iff]
  constructor
  · rintro h _ ⟨_, _, t⟩
    exact ordinary_complete (h t)
  · exact fun h {_ m _} t => (ordinary_iff m).mp (h m ⟨_, _, t⟩)

end FrontierResearch
