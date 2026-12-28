import K5.CarrierSign
import K5.CarrierBalance
import K5.MinimalBalance

/-! Reduction to chains dominated by a narrow pair. -/

namespace K5.Pattern4
open Finset

variable {m t D : ℕ}

private theorem match_full {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (s : ι → Finset κ) (C : Finset ι)
    (hh : ∀ A ⊆ C, A.card ≤ (A.biUnion s).card) :
    ∃ f : ↥C ↪ κ, ∀ j, f j ∈ s j.val := by
  suffices h : ∀ A : Finset ↥C, A.card ≤ (A.biUnion fun j => s j.val).card by
    obtain ⟨f,hin,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp h
    exact ⟨⟨f,hin⟩,hf⟩
  intro A
  have hs : A.image Subtype.val ⊆ C := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact j.property
  have h := hh _ hs
  rwa [card_image_of_injective _ Subtype.val_injective,image_biUnion] at h

/-- An odd assignment with admissible signs cannot have a strictly
positive functional on every small chain with a narrow upper bound. -/
theorem impossible (p : Pattern4 m t D) (hm : 6 ≤ m) (_hd : 4 ≤ D)
    (π : Fin t → Fin (m-1))
    (ha : ∀ X c, c ∈ p.actual X → ∀ z, π z = π c → z = c)
    (hπ : ∀ U : Finset (Fin t), U.card ≤ (U.image π).card + (D-4))
    (H : Pair m → Fin (m-1) → ℝ)
    (ho : ∀ z, Small z → H z.swap = -H z)
    (hp : ∀ z, Small z → ∀ c, c ∉ (p.S z.2).image π → 0 ≤ H z c)
    (hn : ∀ z, Small z → ∀ c, c ∉ (p.S z.1).image π → H z c ≤ 0)
    (hs : ∀ C : Finset (Pair m), (∀ z ∈ C, Small z) →
      (∀ z ∈ C, ∀ y ∈ C, z ≤ y ∨ y ≤ z) →
      (∃ y, Small y ∧ p.Narrow y ∧ ∀ z ∈ C, z ≤ y) →
      ∃ l : (Fin (m-1) → ℝ) →ₗ[ℝ] ℝ, ∀ z ∈ C, 0 < l (H z)) : False := by
  obtain ⟨V,hvo,hvp,hvz,hvs,hvi⟩ := p.perturb π H ho hp hn
    (fun C h => hs C h.1 h.2.1 h.2.2)
  obtain ⟨C,w,hc,hsmall,hchain,hw,hb⟩ := p.balance_small π V hm ha (fun z _ => hvo z) hvp
  obtain ⟨A,u,hac,hane,hup,hub,hli⟩ := minimal_balance V C hc w hw hb
  have hsa : ∀ z ∈ A, Small z := fun z hz => hsmall _ (hac hz)
  have hca : Chain A := fun z hz y hy => hchain _ (hac hz) _ (hac hy)
  by_cases hbad : (A.biUnion (p.carrier π)).card < A.card
  · obtain ⟨l,hl⟩ := hvs A ⟨hsa,hca,p.narrow_of_defect π hπ hca hsa hbad⟩
    have h : 0 < l (∑ z ∈ A, u z • V z) := by
      rw [map_sum]
      apply sum_pos _ hane
      intro z hz
      rw [map_smul,smul_eq_mul]
      exact mul_pos (hup z hz) (hl z hz)
    rw [hub,map_zero] at h
    exact lt_irrefl _ h
  have hh : ∀ B ⊆ A, B.card ≤ (B.biUnion (p.carrier π)).card := by
    intro B hba
    by_cases ha' : A ⊆ B
    · rw [Subset.antisymm hba ha']
      exact le_of_not_gt hbad
    exact size_of_independent _ V B hvz (hli B ⟨hba,ha'⟩)
  have hi := hvi A (hca.separated hsa) (match_full _ A hh)
  have zero := Fintype.linearIndependent_iff.mp hi (fun a => u a.val)
    ((sum_coe_sort A (fun a => u a • V a)).trans hub)
  obtain ⟨z,hz⟩ := hane
  exact (hup _ hz).ne' (zero ⟨z,hz⟩)

end K5.Pattern4
