import K5.Weighted.Shortfall

namespace K5

variable {m n t u : ℕ}

def liftVertex (e : Fin m ↪ Fin n) : Vertex m ↪ Vertex n where
  toFun A := ⟨A.val.map e, by rw [Finset.card_map, A.property]⟩
  inj' := fun _ _ h => Subtype.ext (Finset.map_injective e (congrArg Subtype.val h))

def restrictPalette (P : PaletteAssignment n u) (e : Fin m ↪ Fin n)
    (g : Fin t ↪ Fin u) : PaletteAssignment m t :=
  fun A => Finset.univ.filter fun j => g j ∈ P (liftVertex e A)

theorem Separated.restrict {P : PaletteAssignment n u} (hp : Separated P)
    (e : Fin m ↪ Fin n) (g : Fin t ↪ Fin u) : Separated (restrictPalette P e g) := by
  intro A B h
  have ha : KneserAdj (liftVertex e A) (liftVertex e B) := (Finset.disjoint_map e).mpr h
  exact Finset.disjoint_left.mpr fun _ hi hj => Finset.disjoint_left.mp (hp ha)
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

def removed (g : Fin t ↪ Fin u) : Finset (Fin u) :=
  Finset.univ \ Finset.univ.map g

theorem removed_card (g : Fin t ↪ Fin u) : (removed g).card = u - t := by
  unfold removed
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map]
  simp

/-- Count withdrawn colors that occur away from their assigned center. -/
def exceptions (P : PaletteAssignment n u) (z : Fin u → Fin n) (c : Fin u) : ℕ :=
  ((colorClass P c).filter fun A => z c ∉ A.val).card

/-- At a retained center one unit of point weight pays for each removed color.
No condition is needed on the centers outside the retained ground set. -/
def Fits (w : PointWeight n) (v : PointWeight m) (e : Fin m ↪ Fin n)
    (g : Fin t ↪ Fin u) (z : Fin u → Fin n) : Prop :=
  ∀ i, v i + ((removed g).filter fun c => z c = e i).card ≤ w (e i)

theorem Fits.demand {w : PointWeight n} {v : PointWeight m} {e : Fin m ↪ Fin n}
    {g : Fin t ↪ Fin u} {z : Fin u → Fin n} (hf : Fits w v e g z)
    (s : ℕ) (A : Vertex m) :
    weightedDemand s v A + ((removed g).filter fun c => z c ∈ (liftVertex e A).val).card ≤
      weightedDemand s w (liftVertex e A) := by
  unfold PointWeight at v w
  have hc := Finset.sum_card_fiberwise_eq_card_filter (removed g) (A.val.map e) z
  rw [Finset.sum_map] at hc
  change s + A.val.sum v + ((removed g).filter fun c => z c ∈ A.val.map e).card ≤
    s + (A.val.map e).sum w
  rw [← hc, Finset.sum_map, Nat.add_assoc, ← Finset.sum_add_distrib]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hf i) _

private theorem palette_cost (P : PaletteAssignment n u) (e : Fin m ↪ Fin n)
    (g : Fin t ↪ Fin u) (z : Fin u → Fin n) (A : Vertex m) :
    (P (liftVertex e A)).card ≤ (restrictPalette P e g A).card +
      ((removed g).filter fun c => z c ∈ (liftVertex e A).val).card +
      ((removed g).filter fun c => c ∈ P (liftVertex e A) ∧ z c ∉ (liftVertex e A).val).card := by
  let B := liftVertex e A
  let X := (restrictPalette P e g A).map g
  let Y := (removed g).filter fun c => z c ∈ B.val
  let Z := (removed g).filter fun c => c ∈ P B ∧ z c ∉ B.val
  have sub : P B ⊆ (X ∪ Y) ∪ Z := by
    intro c hc
    by_cases hm : c ∈ Finset.univ.map g
    · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩, rfl⟩))
    · have hr : c ∈ removed g := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hm⟩
      by_cases hz : z c ∈ B.val
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,hz⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,hc,hz⟩)
  have hl : (P B).card ≤ X.card + Y.card + Z.card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  unfold X at hl
  rw [Finset.card_map] at hl
  exact hl

private theorem sum_lift_le (e : Fin m ↪ Fin n) (f : Vertex n → ℕ) :
    (∑ A, f (liftVertex e A)) ≤ ∑ B, f B := by
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Simultaneous deletion of vertices and colors, allowing repeated centers.
Only occurrences outside the assigned stars need to be charged. -/
theorem restrict_shortfall (s : ℕ) (P : PaletteAssignment n u)
    {w : PointWeight n} {v : PointWeight m} {e : Fin m ↪ Fin n}
    {g : Fin t ↪ Fin u} {z : Fin u → Fin n} (hf : Fits w v e g z) :
    shortfall (weightedDemand s v) (restrictPalette P e g) ≤
      shortfall (weightedDemand s w) P + ∑ c ∈ removed g, exceptions P z c := by
  let D := fun B => weightedDemand s w B - (P B).card
  let E := fun B : Vertex n => ((removed g).filter fun c => c ∈ P B ∧ z c ∉ B.val).card
  calc
    _ ≤ ∑ A, (D (liftVertex e A) + E (liftVertex e A)) := by
      unfold shortfall
      refine Finset.sum_le_sum fun A _ => ?_
      have hd := hf.demand s A
      have hp := palette_cost P e g z A
      unfold D E
      omega
    _ ≤ ∑ B, (D B + E B) := sum_lift_le e (fun B => D B + E B)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      apply congrArg (fun a => shortfall (weightedDemand s w) P + a)
      unfold E exceptions colorClass
      simp only [Finset.filter_filter, Finset.card_filter]
      rw [Finset.sum_comm]

theorem restrict_near_stars (s : ℕ) (P : PaletteAssignment n u)
    {w : PointWeight n} {v : PointWeight m} {e : Fin m ↪ Fin n}
    {g : Fin t ↪ Fin u} {z : Fin u → Fin n} (hf : Fits w v e g z)
    (hx : ∀ c ∈ removed g, exceptions P z c ≤ 1) :
    shortfall (weightedDemand s v) (restrictPalette P e g) ≤
      shortfall (weightedDemand s w) P + (u - t) := by
  apply (restrict_shortfall s P hf).trans
  apply Nat.add_le_add_left
  have hc := Finset.sum_le_sum hx
  simpa [removed_card] using hc

end K5
