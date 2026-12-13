import FrontierResearch.Counter.ListCode

namespace FrontierResearch.Counter.Coding

variable {S α β : Type} {v : S → Regs} {c : α → Nat} {d : β → Nat} {l : S → List α}

theorem rev (hl : Can v (fun s => seq c (l s))) :
    Can v (fun s => seq c (l s).reverse) := by
  refine (fold_left (d := seq c) (z := fun _ => []) (fun _ a x => x::a) hl
    (Can.lit 0) (fun _ _ _ _ ha hx => hx.pair ha)).ext ?_
  intro s
  have eq : ∀ (u a : List α), u.foldl (fun b x => x::b) a = u.reverse ++ a := by
    intro u
    induction u with
    | nil => simp
    | cons x u ih => intro a; simp [ih]
  simp only [eq,List.append_nil]

theorem fold_right {z : S → β} (step : S → α → β → β)
    (hl : Can v (fun s => seq c (l s))) (hz : Can v (fun s => d (z s)))
    (hs : ∀ {T : Type} {w : T → Regs} (π : T → S) (x : T → α) (a : T → β),
      Ext v w π → Can w (fun t => c (x t)) → Can w (fun t => d (a t)) →
      Can w (fun t => d (step (π t) (x t) (a t)))) :
    Can v (fun s => d ((l s).foldr (step s) (z s))) := by
  refine (fold_left (d := d) (z := z) (fun s a x => step s x a) (rev hl) hz
    (fun π a x e ha hx => hs π x a e hx ha)).ext ?_
  intro s; rw [List.foldl_reverse]

theorem mapped (f : S → α → β) (hl : Can v (fun s => seq c (l s)))
    (hf : ∀ {T : Type} {w : T → Regs} (π : T → S) (x : T → α),
      Ext v w π → Can w (fun t => c (x t)) → Can w (fun t => d (f (π t) (x t)))) :
    Can v (fun s => seq d ((l s).map (f s))) := by
  refine (fold_right (d := seq d) (z := fun _ => []) (fun s x a => f s x :: a)
    hl (Can.lit 0) (fun π x _ e hx ha => (hf π x e hx).pair ha)).ext ?_
  intro s; rw [List.map_eq_foldr]

theorem appended {k : S → List α} (hl : Can v (fun s => seq c (l s)))
    (hk : Can v (fun s => seq c (k s))) :
    Can v (fun s => seq c (l s ++ k s)) := by
  refine (fold_right (d := seq c) (z := k) (fun _ x a => x :: a)
    hl hk (fun _ _ _ _ hx ha => hx.pair ha)).ext ?_
  intro s
  have aux (u : List α) : u.foldr (fun x a => x::a) (k s) = u ++ k s := by
    induction u <;> simp_all only [List.foldr_nil,List.nil_append,List.foldr_cons,List.cons_append]
  rw [aux]

abbrev ns := seq (id : Nat → Nat)

theorem omitNum {xs : S → List Nat} {r : S → Nat} (hl : Can v (fun s => ns (xs s)))
    (hr : Can v r) :
    Can v (fun s => ns ((xs s).filter (fun i => i != r s))) := by
  refine (fold_right (c := id) (l := xs) (d := ns) (z := fun _ => [])
    (fun s x a => if x = r s then a else x :: a) hl (Can.lit 0) ?_).ext ?_
  · intro T w π x a e hx ha
    refine (hx.ifEq (e hr) ha (hx.pair ha)).ext ?_
    intro t
    simp only [id_eq]
    split <;> rfl
  · intro s
    induction xs s with
    | nil => rfl
    | cons x l ih =>
      rw [List.foldr_cons,List.filter_cons]
      unfold ns at ih ⊢
      by_cases h : x = r s <;> simp [h,seq,ih]

end FrontierResearch.Counter.Coding
