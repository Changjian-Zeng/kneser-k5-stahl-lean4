import K5.CarrierBase
import Mathlib.Tactic.DeriveFintype

namespace K5.Pattern4

/-- The named record determines the support on each side. The sign
also fixes the orientation on coordinates shared by the two sides. -/
structure Label (t : ℕ) where
  kind : Fin 16
  left : Finset (Fin t)
  right : Finset (Fin t)
  sign : Bool
  deriving DecidableEq, Fintype

variable {t : ℕ}

def Label.rev (j : Label t) : Label t := ⟨j.kind,j.right,j.left,!j.sign⟩

def Label.supp (j : Label t) : Finset (Fin t) := j.left ∪ j.right

@[simp] theorem Label.rev_rev (j : Label t) : j.rev.rev = j := by
  simp [Label.rev]

@[simp] theorem Label.supp_rev (j : Label t) : j.rev.supp = j.supp := by
  simp [Label.rev,Label.supp,Finset.union_comm]

end K5.Pattern4
