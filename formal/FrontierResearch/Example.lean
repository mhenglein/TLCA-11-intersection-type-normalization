import FrontierResearch.Signed

/-! The TLCA example is the single input x → x. The flag retains the
unsplit conjunct. Both equations match by definitional equality. -/
namespace FrontierResearch

/-- The printed a₁ and a₂ are atoms 0 and 1 respectively. -/
def printed : Theory :=
  let a := Ty.atom 0
  let b := Ty.atom 1
  [(a, .meet (.arr b a) (.arr a a)), (b, .arr a b)]

def printedSpec : Signed.Spec := [(.arr (.atom 0) (.atom 0), true)]

theorem Signed.printed_instance : Signed.generate printedSpec = printed := rfl

def valuation := Signed.solution printedSpec

theorem printed_model : Models printed valuation := Signed.signed_model printedSpec

theorem printed_safe : Safe printed := Signed.signed_safe printedSpec

end FrontierResearch
