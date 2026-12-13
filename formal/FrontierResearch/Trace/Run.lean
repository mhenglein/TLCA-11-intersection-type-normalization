import FrontierResearch.Trace.Compile
import FrontierResearch.Candidates
import OneRedex.Guard

namespace FrontierResearch.Trace

def expander := Term.lam (.app (.var 0) ident)
def forward := Term.lam (.lam (.app (.var 1) (.var 0)))

def value : Slot → Term
  | .mark _ => ident
  | .stop _ => d
  | .grow _ => expander
  | .move _ => forward

theorem ident_typed : Has E g ident Y := .pair (.lam (.var _ _)) (.lam (.var _ _))

theorem value_typed (x : Slot) : Has E g (value x) (actual x) := by
  cases x with
  | mark => exact ident_typed
  | stop =>
    have v : Has E (push N g) (.var 0) (.meet n (.arr n n)) := .var _ _
    exact .lam (.app (.right v) (.left v))
  | grow =>
    have k (a : Ty) : Has E g expander (.arr (.arr Y a) a) :=
      .lam (.app (.var _ _) ident_typed)
    exact .pair (k H) (k N)
  | move =>
    have w (a b c : Ty) (h : Has E (push b (push a g)) (.var 1) (.arr b c)) :
        Has E g forward (.arr a (.arr b c)) := .lam (.lam (.app h (.var _ _)))
    have v (b : Ty) : Has E (push b (push Y g)) (.var 1) (.meet (.arr H H) (.arr N N)) :=
      .var _ _
    exact .pair (w Y H H (.left (v H))) (.pair (w (.arr H N) H N (.var _ _))
      (w Y N N (.right (v N))))

def call (xs : List Slot) (m : Term) := xs.foldr (fun x f => .app f (value x)) m

theorem call_typed (xs : List Slot) (h : Has E g m (curry actual xs a)) :
    Has E g (call xs m) a := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih => exact .app (ih (a := .arr (actual x) a) h) (value_typed x)

def add (u : Term) (s : Nat → Term) : Nat → Term
  | 0 => u
  | i+1 => s i

def env (xs : List Slot) : Nat → Term := xs.foldr (fun x s => add (value x) s) Term.var

theorem env_get {xs : List Slot} (h : xs[i]? = some x) : env xs i = value x := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero => simp at h; subst x; rfl
    | succ i => exact ih (i := i) h

theorem contract (s : Nat → Term) (m u : Term) :
    Step (.app (subst s (.lam m)) u) (subst (add u s) m) := by
  have h : inst (subst (lift s) m) u = subst (add u s) m := by
    simp only [inst,subst_subst]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [lift,subst_rename,one,add,subst_var]
  rw [← h]
  exact .beta _ _

theorem supply (xs : List Slot) (m : Term) :
    Steps (call xs (close xs m)) (subst (env xs) m) := by
  induction xs generalizing m with
  | nil => exact (subst_var m).symm ▸ Steps.refl m
  | cons x xs ih =>
    exact ((ih (.lam m)).under_app (.refl (value x))).trans
      (.cons (contract _ _ _) (.refl _))

theorem Checks.run (h : Checks xs c a) : Steps (subst (env xs) (term c)) d := by
  induction h with
  | stop h _ => rw [term,subst,env_get h]; exact .refl _
  | grow h _ _ ih =>
    rw [term,subst,subst,env_get h]
    exact .cons (.beta _ _) (.cons (contract _ _ ident) (ih _ List.mem_cons_self))
  | move h m _ _ ih =>
    simp only [term,subst,env_get h,env_get m]
    exact .cons (.left (.beta _ _)) (.cons (.beta _ _) (.cons (.beta _ _) ih))

def result (s : Instance) (c : Code) := Term.app (call s.slots (program s c)) ident

theorem accepted_unsafe (h : Accepts s) : ¬ Safe (equations s) := by
  obtain ⟨c,h⟩ := h
  have e : Equal (equations s) (T s) (.meet (T s) (U s)) := .given List.mem_cons_self
  have u : Has (equations s) defaultCtx (program s c) (U s) :=
    .right (.conv (program_typed h) e)
  have v : Has (equations s) defaultCtx (result s c) (.meet n (.arr n n)) :=
    .app (call_typed s.slots u) ident_typed
  have r : Steps (result s c) d := by
    have h₀ := h s.goal.1 List.mem_cons_self
    exact ((supply s.slots (.lam (term c))).under_app (.refl ident)).trans
      (.cons (contract _ _ ident) h₀.run)
  intro safe
  exact not_strong_omega (strong_of_steps (r.under_app r) (safe (.app (.right v) (.left v))))

end FrontierResearch.Trace
