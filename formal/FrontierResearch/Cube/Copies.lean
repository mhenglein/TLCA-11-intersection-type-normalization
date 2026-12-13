import FrontierResearch.Cube.Letters
import FrontierResearch.Cube.Order

namespace FrontierResearch.Cube

def sTy (a b c d : Ty) :=
  Ty.arr (.arr a (.arr b c)) (.arr (.arr d b) (.arr (.meet a d) c))
def kTy (a b : Ty) := Ty.arr a (.arr b a)

def sCase (a b c d : Nat) (x : Bool) :=
  sTy (mark a x) (mark b x) (mark c x) (mark d x)

def kCase (a b : Nat) (x : Bool) := kTy (mark a x) (mark b x)
def copies (f : Bool → Ty) := Ty.meet (f false) (f true)

theorem s_instance (L : Schedule) (n a b c d) (q : Row) :
    Change L (cell n q) ((bit n).map (sCase a b c d))
      (const (sTy (L.value n a) (L.value n b) (L.value n c) (L.value n d))) :=
  ((realize_letter L n a q).arrow
    ((realize_letter L n b q).arrow (accept_letter L n c q))).arrow
  (((realize_letter L n d q).arrow (accept_letter L n b q)).arrow
    ((accept_meet L n a d q).arrow (realize_letter L n c q)))

theorem k_instance (L : Schedule) (n a b) (q : Row) :
    Change L (cell n q) ((bit n).map (kCase a b))
      (const (kTy (L.value n a) (L.value n b))) :=
  (accept_letter L n a q).arrow ((accept_letter L n b q).arrow (realize_letter L n a q))

/-- Choose a fresh scheduled bit after the prefix defining the region. -/
theorem specialize {f : Bool → Ty}
    (fresh : ∀ d, ∃ n, d ≤ n ∧ ∀ q, Change L (cell n q) ((bit n).map f) (const t)) :
    Refines L (copies f) t := by
  intro U
  obtain ⟨d,h⟩ := U.bounded
  obtain ⟨n,e,k⟩ := fresh d
  have proj : Change L U (const (copies f)) ((bit n).map f) := by
    apply Change.project
    intro r _
    change Part (.meet (f false) (f true)) (f (r n))
    cases r n
    · exact .left .same
    · exact .right .same
  apply proj.trans
  apply assemble (P := fun W => Change L W ((bit n).map f) (const t)) U n (fun _ _ _ => Change.join)
  intro r
  by_cases p : U r
  · have eq : inter U (cell n r) = cell n r := by
      ext s
      exact ⟨And.right,fun q => ⟨(h (Same.down q e)) ▸ p,q⟩⟩
    rw [eq]; exact k r
  · exact .empty (fun _ q => p ((h (Same.down q.2 e)).symm ▸ q.1))

end FrontierResearch.Cube
