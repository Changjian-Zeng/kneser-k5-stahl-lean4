import K5.Core.Coloring

namespace K5

/-! The vertices receiving a fixed palette color form a color class. -/

def colorClass {n t : ℕ} (P : PaletteAssignment n t) (c : Fin t) : ColorFamily n :=
  Finset.univ.filter (fun A => c ∈ P A)

theorem mem_colorClass_iff {n t : ℕ} (P : PaletteAssignment n t)
    (c : Fin t) (A : Vertex n) : A ∈ colorClass P c ↔ c ∈ P A := by
  simp [colorClass]

theorem colorClass_isIntersecting {n t : ℕ} (P : PaletteAssignment n t)
    (hP : ∀ ⦃A B : Vertex n⦄, KneserAdj A B → Disjoint (P A) (P B))
    (c : Fin t) : IsIntersecting (colorClass P c) := by
  intro A B hA hB hAB
  have hAc : c ∈ P A := (mem_colorClass_iff P c A).mp hA
  have hBc : c ∈ P B := (mem_colorClass_iff P c B).mp hB
  exact False.elim ((Finset.disjoint_left.mp (hP hAB)) hAc hBc)

end K5
