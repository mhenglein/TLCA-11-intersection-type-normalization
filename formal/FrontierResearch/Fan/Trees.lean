import FrontierResearch.Fan.Instances
import FrontierResearch.Fan.Sound
import FrontierResearch.Marker.Real

namespace FrontierResearch.Cube.Fan

/-- Keep every ordinary typing, since a later use may ask for a different one. -/
def Requests (m : Term) (t : Ty) := ∃ g a, Has [] g m a ∧ t = paint a

def Profile (W : World) (x : Ty) (m : Term) :=
  ∃ i, x = .atom i ∧ ∀ t, W.asks i t ↔ Requests m t

theorem Profile.use (p : Profile W x m) (h : Has [] g m a) : Leq W x (paint a) := by
  obtain ⟨i,rfl,k⟩ := p
  exact .request ((k _).mpr ⟨_,_,h,rfl⟩) (bare_paint a)

theorem Profile.gather (p : Profile W y m) (sn : Strong m) (ds : List Ty)
    (h : ∀ {g a}, Has [] g m a → Leq W x (prefixTy ds a)) :
    Leq W x (chain ds y) := by
  obtain ⟨i,rfl,k⟩ := p
  obtain ⟨_,_,seed⟩ := ordinary_complete sn
  apply Leq.collect ds ⟨_,(k _).mpr ⟨_,_,seed,rfl⟩⟩
  intro t req
  obtain ⟨_,_,e,rfl⟩ := (k t).mp req
  exact h e

theorem Profile.call (p : Profile W x f) (q : Profile W y u) (h : Has [] g (.app f u) a) :
    Leq W x (.arr y (paint a)) := by
  apply below_app [y] h
  intro _ _ hf hu
  exact (p.use hf).trans (.arr (q.use hu) .refl)

theorem Profile.apply (p : Profile W x f) (q : Profile W y u) (r : Profile W z (.app f u))
    (sn : Strong (.app f u)) : Leq W x (.arr y z) :=
  r.gather sn [y] (fun h => p.call q h)

theorem Models.one (h : Leq W a b) : Models [includeTy a b] W := by
  intro x y e
  obtain ⟨rfl,rfl⟩ : x = a ∧ y = .meet a b := by
    simpa only [includeTy,List.mem_singleton,Prod.mk.injEq] using e
  exact ⟨.both .refl h,.left⟩

theorem Models.append (p : Models E W) (q : Models F W) : Models (E ++ F) W := by
  intro x y e
  exact (List.mem_append.mp e).elim (fun h => p h) (fun h => q h)

theorem Models.cons (p : Leq W a b) (q : Models E W) : Models (includeTy a b :: E) W :=
  (Models.one p).append q

/-- The interval of a tree supports all the needed profiles simultaneously.
The prescribed term at each node depends only on the syntax of the tree. -/
theorem assign_tree (t : Tree) (i : Nat) (sn : Strong t.term) :
    ∃ v : Nat → Term, v i = t.term ∧ ∀ W, Rich W →
      (∀ j, i ≤ j → j < i+t.count → Profile W (node j) (v j)) → Models (t.code i) W := by
  induction t generalizing i with
  | S =>
    refine ⟨fun _ => sTerm,rfl,fun W ok a => Models.one ?_⟩
    exact (a i (Nat.le_refl _) (by simp [Tree.count])).gather sn [] (fun h => req_s ok i h)
  | K =>
    refine ⟨fun _ => kTerm,rfl,fun W ok a => Models.one ?_⟩
    exact (a i (Nat.le_refl _) (by simp [Tree.count])).gather sn [] (fun h => req_k ok i h)
  | app f u ih jh =>
    let k := i+1+f.count
    obtain ⟨l,hl,left⟩ := ih (i+1) (Marker.sn_fun sn)
    obtain ⟨r,hr,right⟩ := jh k (Marker.sn_arg sn)
    let v := fun j => if j = i then Term.app f.term u.term else if j < k then l j else r j
    refine ⟨v,by simp [v,Tree.term],?_⟩
    intro W ok a
    have lf := f.pos
    have lu := u.pos
    simp only [Tree.count] at a
    have root : Profile W (node i) (.app f.term u.term) := by
      have s := a i (Nat.le_refl _) (by omega)
      simpa only [v,if_pos rfl] using s
    have l' (j) (low : i+1 ≤ j) (up : j < k) : Profile W (node j) (l j) := by
      have s := a j (by omega) (by omega)
      rwa [show v j = l j by simp [v,show j ≠ i by omega,up]] at s
    have r' (j) (low : k ≤ j) (up : j < k+u.count) : Profile W (node j) (r j) := by
      have s := a j (by omega) (by omega)
      rwa [show v j = r j by simp [v,show j ≠ i by omega,Nat.not_lt_of_le low]] at s
    have x := l' (i+1) (Nat.le_refl _) (by omega)
    have y := r' k (Nat.le_refl _) (by omega)
    rw [hl] at x
    rw [hr] at y
    exact Models.cons (x.apply y root sn) ((left W ok l').append (right W ok r'))

end FrontierResearch.Cube.Fan
