import K5.Core.Basic

/-! The lower bound for independent five-sets, with subtraction and rounding in ℕ. -/

namespace K5

open Finset

/-- The ceiling of the common-neighbor product for five-sets.
The value on an empty ground set is zero. -/
def J (v e : ℕ) : ℕ :=
  ((∏ i ∈ range 5, (v^2 - i*(v+2*e))) + 120*v^5 - 1) / (120*v^5)

end K5

