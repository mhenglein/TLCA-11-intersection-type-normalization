import FrontierResearch.Cube.Tree

namespace FrontierResearch.Cube

def Solves (E : Theory) (v : Nat → Ty) := Eventually (fun L => Sound E L (assign v))

theorem Solves.safe (h : Solves E v) : FiniteSafe E := by
  obtain ⟨_,t⟩ := Eventually.witness h
  exact t.safe

theorem Solves.one (p : tr (assign v) x ⪯ tr (assign v) y) :
    Solves [includeTy x y] v := by
  apply Eventually.map p
  intro L h a b e
  obtain ⟨rfl,rfl⟩ : a = x ∧ b = .meet x y := by
    simpa only [includeTy,List.mem_singleton,Prod.mk.injEq] using e
  exact ⟨Refines.both .refl h,.proj (.left .same)⟩

theorem Solves.combine (l : Solves F v) (r : Solves G v) (e : Solves [a] v) :
    Solves (a :: (F ++ G)) v := by
  apply Eventually.map (Eventually.both e (Eventually.both l r))
  intro L h x y p
  rcases List.mem_cons.mp p with q|q
  · exact h.1 (List.mem_singleton.mpr q)
  · exact (List.mem_append.mp q).elim (fun t => h.2.1 t) (fun t => h.2.2 t)

/-- The witnesses at the two children use disjoint intervals. The
assignment outside the current subtree is completely arbitrary. -/
theorem Tree.realized {t : Tree} (i : Nat) (typed : Has [] g t.term a) :
    ∃ w : Nat → Ty, w i = paint a ∧ ∀ v, (∀ j, i ≤ j → j < i+t.count → v j = w j) →
      Solves (t.code i) v := by
  induction t generalizing i a with
  | S =>
    refine ⟨fun _ => paint a,rfl,fun v agree => Solves.one ?_⟩
    rw [tr_sPrint,tr_node,agree i (Nat.le_refl _) (by simp [count])]
    exact s_request _ typed
  | K =>
    refine ⟨fun _ => paint a,rfl,fun v agree => Solves.one ?_⟩
    rw [tr_kPrint,tr_node,agree i (Nat.le_refl _) (by simp [count])]
    exact k_request _ typed
  | app f u il ir =>
    obtain ⟨b,c,hf,hu,d⟩ := both_inputs typed
    let k := i+1+f.count
    obtain ⟨l,el,left⟩ := il (i+1) hf
    obtain ⟨r,er,right⟩ := ir k hu
    let w := fun j => if j = i then paint a else if j < k then l j else r j
    have lf := f.pos
    have lu := u.pos
    refine ⟨w,by simp [w],?_⟩
    intro v hv
    simp only [count] at hv
    have vl (j) (p : i+1 ≤ j) (q : j < i+1+f.count) : v j = l j := by
      rw [hv j (by omega) (by omega)]
      simp only [w,if_neg (show j ≠ i by omega),if_pos (show j < k from q)]
    have vr (j) (p : k ≤ j) (q : j < k+u.count) : v j = r j := by
      rw [hv j (by omega) (by omega)]
      simp only [w,if_neg (show j ≠ i by omega),if_neg (Nat.not_lt_of_le p)]
    apply (left v vl).combine (right v vr)
    apply Solves.one
    change tr (assign v) (node (i+1)) ⪯ tr (assign v) (.arr (node k) (node i))
    rw [tr_node,tr,tr_node,tr_node,vl _ (by omega) (by omega),vr _ (by omega) (by omega),
        hv i (by omega) (by omega),el,er,show w i = paint a by simp [w]]
    exact d

/-- For every closed S,K application tree, its paired finite ground
equations preserve strong normalization exactly when that tree does. -/
theorem Tree.safe_iff (t : Tree) (i : Nat) : FiniteSafe (t.code i) ↔ Strong t.term := by
  constructor
  · exact fun h => (finite_iff _).mp h (t.typed i (fun _ => .atom 0))
  · intro sn
    obtain ⟨g,a,h⟩ := ordinary_complete sn
    obtain ⟨w,_,k⟩ := t.realized i h
    exact (k w (fun _ _ _ => rfl)).safe

end FrontierResearch.Cube
