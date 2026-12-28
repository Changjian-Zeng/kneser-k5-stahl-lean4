import K5.Core.ColorClasses
import Mathlib.Combinatorics.SetFamily.Intersecting

namespace K5

/-! Adapters from colored vertices to the set-family language used by EKR. -/

def underlyingColorClass {n t : ℕ} (P : PaletteAssignment n t) (c : Fin t) :
    Finset (Finset (Fin n)) :=
  (colorClass P c).image Subtype.val

theorem underlyingColorClass_card {n t : ℕ} (P : PaletteAssignment n t)
    (c : Fin t) : (underlyingColorClass P c).card = (colorClass P c).card := by
  unfold underlyingColorClass
  exact Finset.card_image_of_injective _ Subtype.val_injective

theorem underlyingColorClass_sized {n t : ℕ} (P : PaletteAssignment n t)
    (c : Fin t) :
    (underlyingColorClass P c : Set (Finset (Fin n))).Sized 5 := by
  intro A hA
  rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
  exact B.property

theorem underlyingColorClass_intersecting {n t : ℕ} (P : PaletteAssignment n t)
    (hP : ∀ ⦃A B : Vertex n⦄, KneserAdj A B → Disjoint (P A) (P B))
    (c : Fin t) :
    (underlyingColorClass P c : Set (Finset (Fin n))).Intersecting := by
  intro A hA B hB hdis
  rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
  rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
  have hAc : c ∈ P A' := (mem_colorClass_iff P c A').mp hA'
  have hBc : c ∈ P B' := (mem_colorClass_iff P c B').mp hB'
  have hAdj : KneserAdj A' B' := hdis
  exact (Finset.disjoint_left.mp (hP hAdj)) hAc hBc

theorem colorClass_card_le_erdos_ko_rado {n t : ℕ}
    (P : PaletteAssignment n t)
    (hP : ∀ ⦃A B : Vertex n⦄, KneserAdj A B → Disjoint (P A) (P B))
    (c : Fin t) (hn : 5 ≤ n / 2) :
    (colorClass P c).card ≤ (n - 1).choose 4 := by
  let U := underlyingColorClass P c
  have hU : (U : Set (Finset (Fin n))).Intersecting :=
    underlyingColorClass_intersecting P hP c
  have hSized : (U : Set (Finset (Fin n))).Sized 5 :=
    underlyingColorClass_sized P c
  have hEKR : U.card ≤ (n - 1).choose (5 - 1) :=
    Finset.erdos_ko_rado hU hSized hn
  rw [show (5 - 1 : ℕ) = 4 by decide] at hEKR
  rw [underlyingColorClass_card P c] at hEKR
  exact hEKR

end K5
