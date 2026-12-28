import K5.Core.Basic

namespace K5

open BigOperators
open scoped BigOperators

abbrev PaletteAssignment (n t : ℕ) := Vertex n → Finset (Fin t)

def PointWeight (n : ℕ) := Fin n → ℕ

def weightedDemand {n : ℕ} (s : ℕ) (w : PointWeight n) (A : Vertex n) : ℕ :=
  s + A.1.sum w

def IsWeightedColoring {n t : ℕ} (demand : Vertex n → ℕ)
    (P : PaletteAssignment n t) : Prop :=
  (∀ A, (P A).card = demand A) ∧
    (∀ ⦃A B⦄, KneserAdj A B → Disjoint (P A) (P B))

def IsSTupleColoring {n s t : ℕ} (P : PaletteAssignment n t) : Prop :=
  IsWeightedColoring (fun _ => s) P

theorem weightedDemand_ge_base {n : ℕ} (s : ℕ) (w : PointWeight n)
    (A : Vertex n) : s ≤ weightedDemand s w A := by
  unfold weightedDemand
  omega

theorem isSTupleColoring_iff {n s t : ℕ} (P : PaletteAssignment n t) :
    IsSTupleColoring (s := s) P ↔
      (∀ A, (P A).card = s) ∧
        (∀ ⦃A B⦄, KneserAdj A B → Disjoint (P A) (P B)) := by
  rfl

end K5
