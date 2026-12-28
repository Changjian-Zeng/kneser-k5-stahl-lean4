import K5.Combinatorics.EKR

namespace K5

open BigOperators
open scoped BigOperators

theorem palette_card_eq_indicator_sum {t : ℕ} (S : Finset (Fin t)) :
    (S.card : ℕ) = ∑ c : Fin t, if c ∈ S then 1 else 0 := by
  classical
  simp

theorem colorClass_card_eq_indicator_sum {n t : ℕ}
    (P : PaletteAssignment n t) (c : Fin t) :
    (colorClass P c).card = ∑ A : Vertex n, if c ∈ P A then 1 else 0 := by
  classical
  unfold colorClass
  symm
  simp

theorem total_colorClass_card_eq_total_palette_card {n t : ℕ}
    (P : PaletteAssignment n t) :
    ∑ c : Fin t, (colorClass P c).card = ∑ A : Vertex n, (P A).card := by
  classical
  calc
    ∑ c : Fin t, (colorClass P c).card =
        ∑ c : Fin t, ∑ A : Vertex n, if c ∈ P A then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      exact colorClass_card_eq_indicator_sum P c
    _ = ∑ A : Vertex n, ∑ c : Fin t, if c ∈ P A then 1 else 0 := by
      exact Finset.sum_comm
    _ = ∑ A : Vertex n, (P A).card := by
      apply Finset.sum_congr rfl
      intro A hA
      exact (palette_card_eq_indicator_sum (P A)).symm

end K5
