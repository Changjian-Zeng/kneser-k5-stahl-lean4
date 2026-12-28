import K5.Weighted.PointWeight

namespace K5

open BigOperators
open scoped BigOperators

def allVertexFinsets (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard 5

def fixedPointFinsets {n : ℕ} (i : Fin n) : Finset (Finset (Fin n)) :=
  (allVertexFinsets n).filter (fun S => i ∈ S)

theorem allVertexFinsets_card (n : ℕ) :
    (allVertexFinsets n).card = n.choose 5 := by
  unfold allVertexFinsets
  simp

theorem vertex_card_eq_choose_five (n : ℕ) :
    Fintype.card (Vertex n) = n.choose 5 := by
  calc
    Fintype.card (Vertex n) = (allVertexFinsets n).card := by
      exact Fintype.card_of_subtype _ (by intro x; simp [allVertexFinsets])
    _ = n.choose 5 := allVertexFinsets_card n

theorem fixedPointFinsets_card {n : ℕ} (i : Fin n) :
    (fixedPointFinsets i).card = (n - 1).choose 4 := by
  unfold fixedPointFinsets allVertexFinsets
  have hsub : ({i} : Finset (Fin n)) ⊆ Finset.univ := by simp
  have hcard := Finset.card_filter_powersetCard_subset
    ({i} : Finset (Fin n)) (Finset.univ : Finset (Fin n)) 5 hsub (by simp)
  simpa using hcard

theorem incidenceCount_eq_fixedPointFinsets_card {n : ℕ} (i : Fin n) :
    incidenceCount i = (fixedPointFinsets i).card := by
  classical
  let V : Finset (Vertex n) := Finset.univ.filter (fun A => i ∈ A.1)
  have hsum : incidenceCount i = V.card := by
    unfold incidenceCount V
    symm
    simp
  have himage : V.image Subtype.val = fixedPointFinsets i := by
    ext S
    simp [V, fixedPointFinsets, allVertexFinsets, Finset.mem_powersetCard, and_comm]
  calc
    incidenceCount i = V.card := hsum
    _ = (V.image Subtype.val).card := by
      symm
      exact Finset.card_image_of_injective _ Subtype.val_injective
    _ = (fixedPointFinsets i).card := by rw [himage]

theorem incidenceCount_eq_choose {n : ℕ} (i : Fin n) :
    incidenceCount i = (n - 1).choose 4 := by
  rw [incidenceCount_eq_fixedPointFinsets_card]
  exact fixedPointFinsets_card i

theorem weightedDemand_sum_closed {n : ℕ} (s : ℕ) (w : PointWeight n) :
    (∑ A : Vertex n, weightedDemand s w A) =
      n.choose 5 * s + (n - 1).choose 4 * (∑ i : Fin n, w i) := by
  unfold PointWeight at w
  calc
    ∑ A : Vertex n, weightedDemand s w A =
        Fintype.card (Vertex n) * s + ∑ i : Fin n, incidenceCount i * w i :=
      weightedDemand_sum_decomposition s w
    _ = n.choose 5 * s + ∑ i : Fin n, incidenceCount i * w i := by
      rw [vertex_card_eq_choose_five]
    _ = n.choose 5 * s + (n - 1).choose 4 * (∑ i : Fin n, w i) := by
      congr 1
      simp_rw [incidenceCount_eq_choose]
      rw [Finset.mul_sum]

theorem weightedDemand_capacity_bound {n s t : ℕ} (w : PointWeight n)
    (P : PaletteAssignment n t)
    (hColor : IsWeightedColoring (weightedDemand s w) P)
    (hn : 5 ≤ n / 2) :
    n.choose 5 * s + (n - 1).choose 4 * (∑ i : Fin n, w i) ≤
      t * (n - 1).choose 4 := by
  rw [← weightedDemand_sum_closed s w]
  exact weighted_total_capacity_bound (weightedDemand s w) P hColor hn

end K5
