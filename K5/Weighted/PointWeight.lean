import K5.Combinatorics.Capacity

namespace K5

open BigOperators
open scoped BigOperators

/-! Point-weight utilities that do not yet use any Stahl-specific counting lemma. -/

def incidenceCount {n : ℕ} (i : Fin n) : ℕ :=
  ∑ A : Vertex n, if i ∈ A.1 then 1 else 0

theorem weightedDemand_eq_base_plus_sum {n : ℕ} (s : ℕ) (w : PointWeight n)
    (A : Vertex n) : weightedDemand s w A = s + A.1.sum w := by
  rfl

theorem weightedDemand_mono {n : ℕ} (s : ℕ) {w v : PointWeight n}
    (h : ∀ i, w i ≤ v i) (A : Vertex n) :
    weightedDemand s w A ≤ weightedDemand s v A := by
  unfold PointWeight at w v
  unfold weightedDemand
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i hi => h i) s

theorem weightedDemand_sum_decomposition {n : ℕ} (s : ℕ) (w : PointWeight n) :
    (∑ A : Vertex n, weightedDemand s w A) =
      Fintype.card (Vertex n) * s +
        ∑ i : Fin n, incidenceCount i * w i := by
  unfold PointWeight at w
  classical
  calc
    ∑ A : Vertex n, weightedDemand s w A =
        (∑ A : Vertex n, s) + ∑ A : Vertex n, A.1.sum w := by
      simp only [weightedDemand, Finset.sum_add_distrib]
    _ = Fintype.card (Vertex n) * s + ∑ A : Vertex n, A.1.sum w := by
      rw [show (∑ A : Vertex n, s) = Fintype.card (Vertex n) * s by simp]
    _ = Fintype.card (Vertex n) * s +
          ∑ A : Vertex n, ∑ i : Fin n, if i ∈ A.1 then w i else 0 := by
      apply congrArg (fun x => Fintype.card (Vertex n) * s + x)
      apply Finset.sum_congr rfl
      intro A hA
      simp
    _ = Fintype.card (Vertex n) * s +
          ∑ i : Fin n, ∑ A : Vertex n, if i ∈ A.1 then w i else 0 := by
      congr 1
      exact Finset.sum_comm
    _ = Fintype.card (Vertex n) * s +
          ∑ i : Fin n, incidenceCount i * w i := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      unfold incidenceCount
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A hA
      by_cases hAi : i ∈ A.1 <;> simp [hAi]

theorem incidenceCount_sum_eq_four_mul_card {n : ℕ} :
    (∑ i : Fin n, incidenceCount i) = 5 * Fintype.card (Vertex n) := by
  classical
  calc
    ∑ i : Fin n, incidenceCount i =
        ∑ i : Fin n, ∑ A : Vertex n, if i ∈ A.1 then 1 else 0 := by
      rfl
    _ = ∑ A : Vertex n, ∑ i : Fin n, if i ∈ A.1 then 1 else 0 := by
      exact Finset.sum_comm
    _ = ∑ A : Vertex n, A.1.card := by
      apply Finset.sum_congr rfl
      intro A hA
      simp
    _ = ∑ A : Vertex n, 5 := by
      apply Finset.sum_congr rfl
      intro A hA
      exact A.property
    _ = 5 * Fintype.card (Vertex n) := by simp [Nat.mul_comm]

end K5
