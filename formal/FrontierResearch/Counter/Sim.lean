import FrontierResearch.Counter.Reads

namespace FrontierResearch.Counter
open Trace hiding n

variable {P : Program} {xs : Bank} {p q r t i j : Nat} {c : Code}

theorem accepts_start : Accepts (table P p) ↔ ∃ c, Scene P p [] c := by
  simp [Accepts,table,entries,Scene,ctrl,guard,env]

theorem scene_stop (ok : allowed P xs)
    (op : Fixed P xs.length i (halt (symbols P))) :
    Scene P t xs (.stop i) ↔ t = 0 := by
  constructor
  · intro s
    have h := (stop_row (op (fun _ => 1))).mp s.1
    unfold pc unit at h
    grind
  · rintro rfl
    refine ⟨(stop_row (op _)).mpr (.inr (.inl rfl)),(stop_row (op _)).mpr (.inl rfl),?_⟩
    intro j x h
    exact (stop_row (op _)).mpr (.inr (.inr ⟨x,ok x (List.mem_of_getElem? h),rfl⟩))

theorem scene_grow (ok : allowed P xs)
    (op : Fixed P xs.length i (grow (symbols P) p r q)) :
    Scene P t xs (.grow i c) ↔ t = p ∧ Scene P q ((r+1) :: xs) c := by
  constructor
  · rintro ⟨a,b,d⟩
    have e := (grow_row (op (fun _ => 1))).mp a
    have f := (grow_row (op (fun _ => 0))).mp b
    have ec : t = p ∧ Checks (.mark 1 :: ctrl P xs.length) c (pc q) := by
      unfold ctrl pc unit at *; grind
    have ef : Checks (.mark 0 :: guard P xs.length) c 0 ∧
        Checks (.mark 2 :: guard P xs.length) c (unit (r+1)) := by
      unfold guard pc unit at *; grind
    refine ⟨ec.1,by rw [List.length_cons,ctrl_add]; exact ec.2,
      by rw [List.length_cons,guard_add]; exact ef.1,?_⟩
    intro j x h
    rw [List.length_cons]
    cases j with
    | zero =>
      simp at h
      subst x
      rw [cell_new]; exact ef.2
    | succ j =>
      rw [cell_add]
      have w := (grow_row (op (fun i => if i=j then 2 else 0))).mp (d j x h)
      unfold cell pc unit at *
      grind
  · rintro ⟨rfl,a,b,d⟩
    rw [List.length_cons,ctrl_add] at a
    rw [List.length_cons,guard_add] at b
    have v := d 0 (r+1) rfl
    rw [List.length_cons,cell_new] at v
    refine ⟨(grow_row (op _)).mpr (.inr (.inl ⟨rfl,a⟩)),
      (grow_row (op _)).mpr (.inl ⟨rfl,b,v⟩),?_⟩
    intro j x h
    have s := d (j+1) x h
    rw [List.length_cons,cell_add] at s
    exact (grow_row (op _)).mpr (.inr (.inr ⟨x,ok x (List.mem_of_getElem? h),rfl,s⟩))

theorem zero_out (op : Fixed P xs.length i (testZero (symbols P) p r q))
    (h : Scene P t xs (.move i j c)) :
    t = p ∧ counts xs r = 0 ∧ Scene P q xs c := by
  obtain ⟨a,b,d⟩ := h
  have e := ((zero_row (op (fun _ => 1))).mp a).2
  have f := ((zero_row (op (fun _ => 0))).mp b).2
  have u : ∀ l x, xs[l]? = some x → x ≠ r+1 ∧ Checks (cell P xs.length l) c (unit x) := by
    intro l x h
    have w := ((zero_row (op (fun k => if k=l then 2 else 0))).mp (d l x h)).2
    unfold cell pc unit at *; grind
  refine ⟨by unfold pc unit at *; grind,?_,by unfold ctrl pc unit at *; grind,
    by unfold guard pc unit at *; grind,fun l x h => (u l x h).2⟩
  apply List.count_eq_zero.mpr
  intro hx
  obtain ⟨l,h⟩ := List.mem_iff_getElem?.mp hx
  exact (u l _ h).1 rfl

theorem zero_in (ok : allowed P xs) (z : counts xs r = 0)
    (op : Fixed P xs.length i (testZero (symbols P) p r q))
    (m : Fixed P xs.length j (.mark 0)) (h : Scene P q xs c) :
    Scene P p xs (.move i j c) := by
  refine ⟨(zero_row (op _)).mpr ⟨m _,.inr (.inl ⟨rfl,h.1⟩)⟩,
    (zero_row (op _)).mpr ⟨m _,.inl ⟨rfl,h.2.1⟩⟩,?_⟩
  intro l x hx
  have mem := List.mem_of_getElem? hx
  have ne : x ≠ r+1 := by
    rintro rfl
    exact List.count_eq_zero.mp z mem
  exact (zero_row (op _)).mpr ⟨m _,.inr (.inr ⟨x,ok x mem,ne,rfl,h.2.2 l x hx⟩)⟩

end FrontierResearch.Counter
