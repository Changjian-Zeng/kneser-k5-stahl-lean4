import K5.Omissions

namespace K5.Prefix

def deg (R : ColorFamily 13) (x : Fin 13) := (R.filter fun A => x ∈ A.val).card

def codeg (R : ColorFamily 13) (x y : Fin 13) :=
  (R.filter fun A => x ∈ A.val ∧ y ∈ A.val).card

def ends : Finset (Fin 13) := {0,1}

/-- Counts in the three layers of a paired template at order thirteen. -/
def MatchShape (T : ColorFamily 13) : Prop :=
  ∀ j : Fin 3, (T.filter fun A => (A.val ∩ ends).card = j.val).card =
    if j.val = 0 then 112 else if j.val = 1 then 320 else 0

end K5.Prefix
