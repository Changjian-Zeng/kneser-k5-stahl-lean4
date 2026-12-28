import K5.Combinatorics.Counting

namespace K5

open BigOperators
open scoped BigOperators

/-! A first global necessary condition obtained by summing the EKR bounds. -/

theorem weighted_total_capacity_bound {n t : ℕ}
    (demand : Vertex n → ℕ) (P : PaletteAssignment n t)
    (hColor : IsWeightedColoring demand P)
    (hn : 5 ≤ n / 2) :
    (∑ A : Vertex n, demand A) ≤ t * ((n - 1).choose 4) := by
  have hDisjoint : ∀ ⦃A B : Vertex n⦄,
      KneserAdj A B → Disjoint (P A) (P B) := hColor.2
  have hEach : ∀ c : Fin t, (colorClass P c).card ≤ (n - 1).choose 4 := by
    intro c
    exact colorClass_card_le_erdos_ko_rado P hDisjoint c hn
  have hColorSum :
      (∑ c : Fin t, (colorClass P c).card) ≤
        ∑ c : Fin t, (n - 1).choose 4 := by
    exact Finset.sum_le_sum (fun c hc => hEach c)
  have hVertexSum :
      (∑ A : Vertex n, demand A) = ∑ A : Vertex n, (P A).card := by
    apply Finset.sum_congr rfl
    intro A hA
    exact (hColor.1 A).symm
  calc
    (∑ A : Vertex n, demand A) = ∑ A : Vertex n, (P A).card := hVertexSum
    _ = ∑ c : Fin t, (colorClass P c).card :=
      (total_colorClass_card_eq_total_palette_card P).symm
    _ ≤ ∑ c : Fin t, (n - 1).choose 4 := hColorSum
    _ = t * ((n - 1).choose 4) := by simp

theorem stuple_total_capacity_bound {n s t : ℕ}
    (P : PaletteAssignment n t)
    (hTuple : IsSTupleColoring (s := s) P)
    (hn : 5 ≤ n / 2) :
    Fintype.card (Vertex n) * s ≤ t * ((n - 1).choose 4) := by
  have hDisjoint : ∀ ⦃A B : Vertex n⦄,
      KneserAdj A B → Disjoint (P A) (P B) := hTuple.2
  have hEach : ∀ c : Fin t, (colorClass P c).card ≤ (n - 1).choose 4 := by
    intro c
    exact colorClass_card_le_erdos_ko_rado P hDisjoint c hn
  have hColorSum :
      (∑ c : Fin t, (colorClass P c).card) ≤
        ∑ c : Fin t, (n - 1).choose 4 := by
    exact Finset.sum_le_sum (fun c hc => hEach c)
  have hVertexSum :
      (∑ A : Vertex n, (P A).card) = Fintype.card (Vertex n) * s := by
    calc
      ∑ A : Vertex n, (P A).card = ∑ A : Vertex n, s := by
        apply Finset.sum_congr rfl
        intro A hA
        simpa using hTuple.1 A
      _ = Fintype.card (Vertex n) * s := by simp
  calc
    Fintype.card (Vertex n) * s = ∑ A : Vertex n, (P A).card := hVertexSum.symm
    _ = ∑ c : Fin t, (colorClass P c).card :=
      (total_colorClass_card_eq_total_palette_card P).symm
    _ ≤ ∑ c : Fin t, (n - 1).choose 4 := hColorSum
    _ = t * ((n - 1).choose 4) := by simp

end K5
