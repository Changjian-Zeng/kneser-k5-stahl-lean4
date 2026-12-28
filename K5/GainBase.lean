import K5.Core.Basic

namespace K5

/-- Additional forbidden four-sets forced by nine exceptions without a common four-set. -/
def extraGain (n : ℕ) : ℕ :=
  let k := n-9
  min (k.choose 3) (k^2 + 2*k - (k+1).choose 2 - 1)

end K5

