import OneRedex.Rules

namespace FrontierResearch.OneEquation

/-- The selector domains depend only on the two source types. -/
def row (x y a b : Ty) : Ty :=
  .meet (.arr (.arr x (.arr y x)) a) (.arr (.arr x (.arr y y)) b)

def combine (p q : Ty × Ty) : Ty × Ty :=
  (row p.1 q.1 p.1 q.1, row p.1 q.1 p.2 q.2)

def pack (E : Theory) : Ty × Ty :=
  E.foldr combine (.atom 0, .atom 0)

end FrontierResearch.OneEquation
