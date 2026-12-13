import FrontierResearch.Total.Calls

namespace FrontierResearch.Total
open FrontierResearch Counter Counter.Coding Cube Bracket SNDiag Suffix

def header : Theory :=
  [ includeTy (node im) (node 0)
  , includeTy comp (.arr (node iu) (.arr (node 0) (node 0)))
  , includeTy (node 0) (.arr (node 1) (.atom 0)) ]

theorem encode (m : Term) : ∃ f, Prim f ∧ ∀ p,
    f (input p) = Coding.theory (rules (translate (.app m (num p)))) := by
  let t : Tree := translate m
  have ha : Can input (fun _ : Nat => theory (t.code (im+1))) :=
    Suffix.fixed t (Can.lit (im+1))
  have hn : Can input (fun s : Nat => s) := by
    exact ⟨_, .arg 0, fun s => rfl⟩
  have hb : Can input (fun s : Nat =>
      theory ((translate (num s)).code (im+1+t.count))) :=
    Suffix.numeral (Can.lit (im+1+t.count)) hn
  have hc : Can input (fun s : Nat =>
      theory ((Tree.app t (translate (num s))).code im)) := by
    exact Suffix.app_code (j := fun _ : Nat => im) (Can.lit im)
      (Can.lit t.count) ha hb
  have hp : Can input (fun _ : Nat => theory header) := Can.lit _
  have hz : Can input (fun _ : Nat => theory (z.code 1)) :=
    Suffix.fixed z (Can.lit 1)
  have hu : Can input (fun _ : Nat => theory (u.code iu)) :=
    Suffix.fixed u (Can.lit iu)
  have all := Counter.Coding.appended hp
    (Counter.Coding.appended hz (Counter.Coding.appended hu hc))
  obtain ⟨f,hf,e⟩ := all
  refine ⟨f,hf,?_⟩
  intro p
  specialize e p
  have app_translate :
      translate (.app m (num p)) = Tree.app (translate m) (translate (num p)) := rfl
  rw [app_translate]
  simpa [header, rules, t, Counter.Coding.theory] using e

end FrontierResearch.Total
