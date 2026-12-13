import FrontierResearch.Counter.Sim

namespace FrontierResearch.Counter
open Trace hiding n

variable {P : Program} {xs : Bank} {p q r t i j : Nat} {c : Code}

theorem spend_out (op : Fixed P xs.length i (dropUnit (symbols P) p r q))
    (h : Scene P t xs (.move i j c)) :
    t = p ∧ xs[j]? = some (r+1) ∧ Scene P q (xs.set j 0) c := by
  obtain ⟨a,b,d⟩ := h
  have e := (drop_row (op (fun _ => 1))).mp a
  have f := (drop_row (op (fun _ => 0))).mp b
  have u : t = p ∧ (ctrl P xs.length)[j]? = some (.mark 1) ∧
      Checks (ctrl P xs.length) c (pc q) := by unfold ctrl pc unit at *; grind
  have v : (guard P xs.length)[j]? = some (.mark 0) ∧
      Checks (guard P xs.length) c 0 := by unfold guard pc unit at *; grind
  have lt := distinct u.2.1 v.1
  have x := (drop_row (op (fun k => if k=j then 2 else 0))).mp
    (d j _ (List.getElem?_eq_getElem lt))
  rw [env_lt lt,if_pos rfl] at x
  have w : xs[j] = r+1 ∧ Checks (cell P xs.length j) c (unit 0) := by
    unfold cell pc unit at *; grind
  refine ⟨u.1,by rw [List.getElem?_eq_getElem lt,w.1],?_⟩
  unfold Scene
  rw [List.length_set]
  refine ⟨u.2.2,v.2,?_⟩
  intro l y hy
  rw [List.getElem?_set,if_pos lt] at hy
  by_cases jl : j = l
  · subst l; simp at hy; subst y; exact w.2
  rw [if_neg jl] at hy
  have z := (drop_row (op (fun k => if k=l then 2 else 0))).mp (d l y hy)
  rw [env_lt lt,if_neg jl] at z
  rcases z with a|b|d|⟨x,_,eq,_,k⟩
  · unfold unit at a; omega
  · cases b.2.1
  · cases d.2.1
  · rw [eq]; exact k

theorem spend_in (ok : allowed P xs) (ix : xs[j]? = some (r+1))
    (op : Fixed P xs.length i (dropUnit (symbols P) p r q))
    (h : Scene P q (xs.set j 0) c) : Scene P p xs (.move i j c) := by
  have lt := (List.getElem?_eq_some_iff.mp ix).1
  unfold Scene at h
  rw [List.length_set] at h
  refine ⟨(drop_row (op _)).mpr (.inr (.inl ⟨rfl,env_lt lt,h.1⟩)),
    (drop_row (op _)).mpr (.inl ⟨rfl,env_lt lt,h.2.1⟩),?_⟩
  intro l x hx
  by_cases jl : j = l
  · subst l
    rw [ix] at hx; cases hx
    have t := h.2.2 j 0 (by simp [lt])
    exact (drop_row (op _)).mpr (.inr (.inr (.inl ⟨rfl,
      by rw [env_lt lt]; simp,t⟩)))
  · have t := h.2.2 l x (by simp [jl,hx])
    exact (drop_row (op _)).mpr (.inr (.inr (.inr ⟨x,ok x (List.mem_of_getElem? hx),
      rfl,by rw [env_lt lt]; simp [jl],t⟩)))

theorem allowed_set (ok : allowed P xs) (j : Nat) : allowed P (xs.set j 0) := by
  intro x hx
  obtain ⟨l,h⟩ := List.mem_iff_getElem?.mp hx
  rw [List.getElem?_set] at h
  split at h
  · split at h
    · cases h; exact List.mem_cons_self
    · cases h
  · exact ok x (List.mem_of_getElem? h)

theorem allowed_add (ok : allowed P xs) (h : (p,Op.inc,r,q) ∈ P) :
    allowed P ((r+1) :: xs) := by
  intro x hx
  rcases List.mem_cons.mp hx with e|mem
  · subst x; exact .tail _ (List.mem_map.mpr ⟨_,h,rfl⟩)
  · exact ok x mem

end FrontierResearch.Counter
