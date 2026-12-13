import FrontierResearch.SProbe.Source

namespace FrontierResearch.SProbe
open Marker Uniform

def B := Ty.atom 0
def C := Ty.atom 1
def BC := Ty.arr B C
def targetTy := shape BC B C BC

theorem id_failure : ¬ Strong (.app (G d) ident) := by
  intro h
  have k := h.inv (Step.beta _ _)
  have r := k.inv (Step.lam (.lam (.right (.left (.beta _ _)))))
  exact Strong.no_loop r (.lam (.lam (.right loop)))

theorem misses : ¬ Sem Test targetTy Name.plain (G d) := by
  intro h
  have typed : Has [] Copy.plain ident (.arr BC BC) := Copy.id_typing
  have ok : Valid [] Test := fun _ _ mem => nomatch mem
  have ht : Sem Test (.arr BC BC) Name.plain ident :=
    fundamental ok typed Term.var (fun i => (stable_type _).quiet (fun _ hs => hs i))
  have app : Sem Test (.arr (.arr BC B) (.arr (.meet BC BC) C)) Name.plain
      (.app (G d) ident) := Arrow.apply h ht
  have sn := (stable_type _).clean app Term.var (fun i => variable_inert i)
  exact id_failure sn

theorem obstruction :
    Has [] Copy.plain S targetTy ∧ Has [] Copy.plain ident (.arr BC BC) ∧
    (∀ a b c e w, Sem Test (shape (.atom a) (.atom b) (.atom c) (.atom e)) w (G d)) ∧
    ¬ Sem Test targetTy Name.plain (G d) := by
  have sn : Strong d := empty_safe (show Has [] Copy.plain d Copy.P from Copy.self_typing)
  exact ⟨S_typed,Copy.id_typing,fun _ _ _ _ _ => all_tests (fun _ => rfl) sn,misses⟩

/-- Change the discarded computation so the right argument can be S itself. -/
theorem tree_failure : ¬ Strong (.app (G (.lam d)) S) := by
  intro h
  have k := h.inv (Step.beta _ _)
  have r := k.inv (Step.lam (.lam (.right (.left (.beta _ _)))))
  have t := r.inv (Step.lam (.lam (.right (.beta _ _))))
  have l := t.inv (Step.lam (.lam (.right (.lam (.left (.beta _ _))))))
  have z := l.inv (Step.lam (.lam (.right (.lam (.right (.beta _ _))))))
  exact Strong.no_loop z (.lam (.lam (.right (.lam loop))))

end FrontierResearch.SProbe
