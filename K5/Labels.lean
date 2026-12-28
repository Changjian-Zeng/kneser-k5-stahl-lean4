import K5.LabelBase
import K5.Carrier
import K5.Projection
import K5.Signed
import K5.Separation

/-!
# From finite label constraints to separating vectors

Each label has a left and a right support. We project both supports,
choose strict signs on their union and lift a generic vector back to
every occurrence of its label. Repeated labels on a chain only require
one positive value of the functional.
-/

namespace K5.Pattern4
open Finset

variable {m t D : ℕ}

namespace Label

variable {k : ℕ}

private def projected (π : Fin t → Fin k) (j : Label t) : Finset (Fin k) :=
  j.supp.image π

private def plus (π : Fin t → Fin k) (j : Label t) : Finset (Fin k) :=
  if j.sign then j.left.image π else j.left.image π \ j.right.image π

private theorem plus_rev (π : Fin t → Fin k) (j : Label t)
    (c : Fin k) (hc : c ∈ projected π j) : c ∈ plus π j.rev ↔ c ∉ plus π j := by
  simp only [projected,supp,image_union,mem_union] at hc
  cases hj : j.sign <;> simp [plus,rev,hj,-mem_image] <;> tauto

private theorem realizable (π : Fin t → Fin k) :
    ∃ v : Label t → Fin k → ℝ,
      (∀ j, v j.rev = -v j) ∧
      (∀ j c, c ∉ j.right.image π → 0 ≤ v j c) ∧
      (∀ j c, c ∉ j.left.image π → v j c ≤ 0) ∧
      ∀ J : Finset (Label t), (∀ j ∈ J, j.rev ∉ J) →
        K5.Pattern.Hall (projected π) J →
        LinearIndependent ℝ (fun j : ↥J => v j.val) := by
  have hs : ∀ i, projected π i.rev = projected π i := by simp [projected]
  have h0 : WeakSign (projected π) (plus π) 0 := by
    simp [WeakSign]
  obtain ⟨v,⟨hz,hp,hn⟩,ho,_,hg⟩ := odd_signed_open (projected π) (plus π)
    rev rev_rev hs (plus_rev π) 0 h0 (by simp) Set.univ isOpen_univ (Set.mem_univ _)
  refine ⟨v,ho,?_,?_,fun J hJ hh => hg J hJ hh.matching⟩
  · intro j c hc
    by_cases h : c ∈ projected π j
    · have hl : c ∈ j.left.image π := by
        simp only [projected,supp,image_union,mem_union] at h
        exact h.resolve_right hc
      exact (hp j c h (by unfold plus; split; exact hl; exact mem_sdiff.mpr ⟨hl,hc⟩)).le
    · exact (hz j c h).ge
  · intro j c hc
    by_cases h : c ∈ projected π j
    · exact (hn j c h (by unfold plus; split; exact hc; exact fun h => hc (mem_sdiff.mp h).1)).le
    · exact (hz j c h).le

private theorem projected_hall (π : Fin t → Fin k)
    (hπ : ∀ U : Finset (Fin t), U.card ≤ (U.image π).card + (D-4))
    (J : Finset (Label t))
    (h : ∀ U ⊆ J, U.Nonempty →
      U.card = 1 ∧ (U.biUnion supp).Nonempty ∨ U.card + (D-4) ≤ (U.biUnion supp).card) :
    K5.Pattern.Hall (projected π) J := by
  intro U hu
  by_cases he : U.Nonempty
  · unfold projected
    rw [← biUnion_image]
    rcases h U hu he with ⟨hc,hn⟩ | ht
    · rw [hc]
      exact card_pos.mpr (image_nonempty.mpr hn)
    · have hh := hπ (U.biUnion supp)
      omega
  · simp [not_nonempty_iff_eq_empty.mp he]

private theorem separate (v : Label t → Fin k → ℝ) (J : Finset (Label t))
    (h : LinearIndependent ℝ (fun j : ↥J => v j.val)) :
    ∃ l : (Fin k → ℝ) →ₗ[ℝ] ℝ, ∀ j ∈ J, 0 < l (v j) := by
  have he : LinearIndependent ℝ (fun j : ↥(J ∪ ∅) => v j.val) := by
    change LinearIndepOn ℝ v ↑(J ∪ ∅)
    rw [union_empty]
    exact h
  obtain ⟨l,hl,_⟩ := K5.Pattern.sep_of_indep J ∅ (by simp) v he
  exact ⟨l,hl⟩

end Label

/-- A labeling suffices if every critical chain has no opposite labels
and its distinct labels satisfy the unprojected Hall estimates. -/
theorem from_labels (p : Pattern4 m t D) (hm : 6 ≤ m) (ht : t = m + D - 5) (hd : 4 ≤ D)
    (f : Pair m → Label t) (odd : ∀ z, Small z → f z.swap = (f z).rev)
    (sub : ∀ z, Small z → (f z).left ⊆ p.S z.1 ∧ (f z).right ⊆ p.S z.2)
    (ok : ∀ C : Finset (Pair m), (∀ z ∈ C, Small z) → Chain C →
      (∃ y, Small y ∧ p.Narrow y ∧ ∀ z ∈ C, z ≤ y) →
      (∀ j ∈ C.image f, j.rev ∉ C.image f) ∧
      (∀ U ⊆ C.image f, U.Nonempty → U.card = 1 ∧ (U.biUnion Label.supp).Nonempty ∨
        U.card + (D-4) ≤ (U.biUnion Label.supp).card)) : False := by
  obtain ⟨π,ha,hπ⟩ := projection hm ht hd p.S p.actual p.sep
    (fun hx => p.one hx.ge) p.witness
  obtain ⟨v,ho,hp,hn,hi⟩ := Label.realizable π
  refine p.impossible hm hd π ha hπ (fun z => v (f z)) ?_ ?_ ?_ ?_
  · intro z hz
    rw [odd z hz,ho]
  · intro z hz c hc
    exact hp _ _ (fun h => hc (image_subset_image (sub z hz).2 h))
  · intro z hz c hc
    exact hn _ _ (fun h => hc (image_subset_image (sub z hz).1 h))
  · intro C hs hchain hy
    obtain ⟨hrev,hall⟩ := ok C hs hchain hy
    have h := hi (C.image f) hrev (Label.projected_hall π hπ _ hall)
    obtain ⟨l,hl⟩ := Label.separate v (C.image f) h
    exact ⟨l,fun z hz => hl (f z) (mem_image_of_mem _ hz)⟩

end K5.Pattern4
