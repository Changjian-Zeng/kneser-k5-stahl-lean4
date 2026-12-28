import K5.Weighted.Shortfall

namespace K5

/-- The union of the three coordinates in a palette record. -/
def support {t : ℕ} (q : Fin 3 → Finset (Fin t)) := Finset.univ.biUnion q

/-- Data on the unmarked points of a five-uniform coloring.
The records at rank three retain the names of the individual palettes. -/
structure Pattern (m t : ℕ) where
  S : Finset (Fin m) → Finset (Fin t)
  Q : Finset (Fin m) → (Fin 3 → Finset (Fin t))
  actual : Finset (Fin m) → Finset (Fin t)
  mono : ∀ {X Y}, X ⊆ Y → S X ⊆ S Y
  four : ∀ {X : Finset (Fin m)}, 2 ≤ X.card → 4 ≤ (S X).card
  five : ∀ {X Y : Finset (Fin m)}, Disjoint X Y → 3 ≤ X.card → 4 ≤ Y.card →
    5 ≤ (S X ∪ S Y).card
  qsub : ∀ {X : Finset (Fin m)}, X.card = 3 → support (Q X) ⊆ S X
  qcard : ∀ {X : Finset (Fin m)}, X.card = 3 → 3 ≤ (support (Q X)).card
  tight : ∀ {X Y : Finset (Fin m)}, Disjoint X Y → X.card = 4 → Y.card = 4 →
    (S X ∪ S Y).card = 5 → ∃ q r, q ≠ r ∧
      (∀ Z ⊆ X, Z.card = 3 → Q Z = q) ∧ (∀ Z ⊆ Y, Z.card = 3 → Q Z = r)
  actual_pos : ∀ {X : Finset (Fin m)}, 5 ≤ X.card → (actual X).Nonempty
  actual_sub : ∀ {X}, actual X ⊆ S X
  sep : ∀ {X Y}, Disjoint X Y → Disjoint (actual X) (S Y)

end K5
