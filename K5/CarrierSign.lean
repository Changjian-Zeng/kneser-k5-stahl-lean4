import K5.CarrierBase
import K5.Signed

/-! Odd sign choices and perturbation on projected supports. -/

namespace K5.Pattern4
open Finset
noncomputable section
open scoped Classical

variable {m t D : ℕ}
variable (p : Pattern4 m t D) (π : Fin t → Fin (m-1)) (H : Pair m → Fin (m-1) → ℝ)

private def favor (z : Pair m) :=
  (Fintype.equivFin (Pair m)) z < (Fintype.equivFin (Pair m)) z.swap

private theorem favor_swap {z : Pair m} (hz : Small z) :
    favor (z.swap) ↔ ¬ favor z := by
  have hn := (Fintype.equivFin (Pair m)).injective.ne hz.ne_swap
  simp only [favor,Prod.swap_swap,not_lt]
  exact lt_iff_le_and_ne.trans ⟨fun h => h.1,fun h => ⟨h,hn⟩⟩

private def signs (z : Pair m) := univ.filter fun c =>
  c ∉ (p.S z.2).image π ∨
  (c ∈ (p.S z.1).image π ∧ (0 < H z c ∨ H z c = 0 ∧ favor z))

private theorem signs_swap (ho : ∀ z, Small z → H z.swap = -H z)
    (z : Pair m) (c : Fin (m-1)) (hc : c ∈ p.carrier π z) :
    c ∈ p.signs π H z.swap ↔ c ∉ p.signs π H z := by
  have hz : Small z := by
    by_contra h
    simp [carrier,h] at hc
  rw [p.carrier_eq π hz,mem_union] at hc
  simp only [signs,mem_filter,mem_univ,true_and,Prod.fst_swap,Prod.snd_swap,
    ho _ hz,Pi.neg_apply,favor_swap hz]
  rcases lt_trichotomy (H z c) 0 with h|h|h
  · simp only [neg_pos,h,not_lt.mpr h.le,h.ne];tauto
  · simp only [h,neg_zero,lt_self_iff_false];tauto
  · simp only [neg_pos,h,not_lt.mpr h.le,h.ne',neg_eq_zero];tauto

private def aux (z : Pair m) : Fin (m-1) → ℝ := if Small z then H z else 0

private theorem aux_signs
    (hp : ∀ z, Small z → ∀ c, c ∉ (p.S z.2).image π → 0 ≤ H z c)
    (hn : ∀ z, Small z → ∀ c, c ∉ (p.S z.1).image π → H z c ≤ 0) :
    WeakSign (p.carrier π) (p.signs π H) (aux H) := by
  constructor
  · intro z c hc
    by_cases hz : Small z
    · rw [p.carrier_eq π hz,mem_union,not_or] at hc
      simpa [aux,hz] using le_antisymm (hn z hz c hc.1) (hp z hz c hc.2)
    · simp [aux,hz]
  constructor
  · intro z c hc h
    by_cases hz : Small z
    · simp only [aux,hz,↓reduceIte]
      rcases (mem_filter.mp h).2 with h|⟨_,h|⟨h,_⟩⟩
      · exact hp _ hz _ h
      · exact h.le
      · exact h.ge
    · simp [aux,hz]
  · intro z c hc h
    by_cases hz : Small z
    · simp only [aux,hz,↓reduceIte]
      by_cases ha : c ∈ (p.S z.1).image π
      · exact le_of_not_gt fun hh => h (mem_filter.mpr ⟨mem_univ _,
          Or.inr ⟨ha,Or.inl hh⟩⟩)
      exact hn _ hz _ ha
    · simp [aux,hz]

def Protected (C : Finset (Pair m)) : Prop :=
  (∀ z ∈ C, Small z) ∧ Chain C ∧ (∃ y, Small y ∧ p.Narrow y ∧ ∀ z ∈ C, z ≤ y)

def Positive (C : Finset (Pair m)) (V : Pair m → Fin (m-1) → ℝ) : Prop :=
  ∃ l : (Fin (m-1) → ℝ) →ₗ[ℝ] ℝ, ∀ z ∈ C, 0 < l (V z)

theorem positive_open (C : Finset (Pair m)) : IsOpen {V | Positive C V} := by
  have h : {V | Positive C V} =
      ⋃ l : (Fin (m-1) → ℝ) →ₗ[ℝ] ℝ, ⋂ z ∈ C,
        {V : Pair m → Fin (m-1) → ℝ | 0 < l (V z)} := by
    ext V
    simp [Positive]
  rw [h]
  exact isOpen_iUnion fun l => isOpen_biInter_finset fun z _ => isOpen_lt continuous_const
    (l.continuous_of_finiteDimensional.comp (continuous_apply z))

theorem perturb
    (ho : ∀ z, Small z → H z.swap = -H z)
    (hp : ∀ z, Small z → ∀ c, c ∉ (p.S z.2).image π → 0 ≤ H z c)
    (hn : ∀ z, Small z → ∀ c, c ∉ (p.S z.1).image π → H z c ≤ 0)
    (hs : ∀ C, p.Protected C → Positive C H) :
    ∃ V : Pair m → Fin (m-1) → ℝ, (∀ z, V z.swap = -V z) ∧
      (∀ z, Small z → ∀ c, c ∉ (p.S z.2).image π → 0 ≤ V z c) ∧
      (∀ z c, c ∉ p.carrier π z → V z c = 0) ∧
      (∀ C, p.Protected C → Positive C V) ∧
      ∀ J : Finset (Pair m), (∀ z ∈ J, z.swap ∉ J) →
        (∃ f : ↥J ↪ Fin (m-1), ∀ z, f z ∈ p.carrier π z.val) →
        LinearIndependent ℝ (fun z : ↥J => V z.val) := by
  let U := ⋂ C : Finset (Pair m), ⋂ (_ : p.Protected C), {V | Positive C V}
  have hu : IsOpen U := isOpen_iInter_of_finite fun C => isOpen_iInter_of_finite fun _ => positive_open C
  have hv : aux H ∈ U := by
    refine Set.mem_iInter.mpr fun C => Set.mem_iInter.mpr fun hC => ?_
    obtain ⟨l,hl⟩ := hs C hC
    exact ⟨l,fun z hz => by simpa [aux,hC.1 z hz] using hl z hz⟩
  have haux (z : Pair m) : aux H z.swap = -aux H z := by
    by_cases hz : Small z
    · simp [aux,hz,small_swap,ho z hz]
    · simp [aux,hz,small_swap]
  obtain ⟨V,hV,hvo,hvU,hi⟩ := odd_signed_open (p.carrier π) (p.signs π H) Prod.swap
    Prod.swap_swap (p.carrier_swap π) (p.signs_swap π H ho)
    (aux H) (p.aux_signs π H hp hn) haux U hu hv
  refine ⟨V,hvo,?_,hV.1,fun C hC => Set.mem_iInter.mp (Set.mem_iInter.mp hvU C) hC,hi⟩
  intro z hz c hc
  by_cases hin : c ∈ p.carrier π z
  · exact (hV.2.1 z c hin (mem_filter.mpr ⟨mem_univ _,Or.inl hc⟩)).le
  exact (hV.1 z c hin).ge

end
end K5.Pattern4
