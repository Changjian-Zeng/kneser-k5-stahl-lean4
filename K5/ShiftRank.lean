import K5.Compression
import K5.PairRank

namespace K5.Shadow
open Finset Cap
variable {n : ℕ}

/-- Shifting a common point into an empty slot removes one intersection. -/
theorem shift_gain (F : ColorFamily n) (hsh : IsLeftShifted F) (i : Fin n)
    {A B : Vertex n} (ha : A ∈ F) (hai : i ∉ A.val) (hbi : i ∉ B.val)
    (hsmall : ∀ j ∈ A.val, i < j)
    (h : 0 < (A.val ∩ B.val).card) :
    ∃ C ∈ F, C.val ⊆ insert i A.val ∧ (C.val ∩ B.val).card + 1 = (A.val ∩ B.val).card := by
  obtain ⟨j,hj⟩ := card_pos.mp h
  have hja := (mem_inter.mp hj).1
  refine ⟨swapVertex i j A, mem_swap_of_shifted hsh (hsmall j hja) ha hja hai, ?_⟩
  rw [swapVertex_val_eq_insert_erase hja hai]
  refine ⟨insert_subset_insert i (erase_subset _ _), ?_⟩
  rw [show insert i (A.val.erase j) ∩ B.val = (A.val ∩ B.val).erase j by
    ext z
    by_cases he : z = i
    · subst z; simp [hbi]
    · simp [he, and_assoc]]
  rw [card_erase_of_mem hj]
  omega

theorem two_inter (hn : 0 < n) (F : ColorFamily n) (hi : IsIntersecting F)
    (hsh : IsLeftShifted F) (A : Vertex n) (ha : A ∈ away F ⟨0,hn⟩)
    (B : Vertex n) (hb : B ∈ away F ⟨0,hn⟩) : 2 ≤ (A.val ∩ B.val).card := by
  obtain ⟨hA,h0⟩ := mem_filter.mp ha
  obtain ⟨hB,h0'⟩ := mem_filter.mp hb
  have hpos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hit_of_inter hi hA hB))
  obtain ⟨C,hC,_,e⟩ := shift_gain F hsh ⟨0,hn⟩ hA h0 h0' (fun j hj =>
    lt_of_le_of_ne (show (⟨0,hn⟩ : Fin n) ≤ j from Nat.zero_le _) (fun h => h0 (h.symm ▸ hj))) hpos
  have := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hit_of_inter hi hC hB))
  omega

/-- At order twelve, repeat the shift for sets avoiding both first points.
The second link is a four-uniform intersecting family on ten points. -/
theorem twelve_rank (F : ColorFamily 12) (hi : IsIntersecting F) (hsh : IsLeftShifted F) :
    (away F 0).card ≤ 160 := by
  let G := away F 0
  let H := G.filter fun A => (1 : Fin 12) ∈ A.val
  have hh : ∀ A ∈ H, (1 : Fin 12) ∈ A.val ∧ (0 : Fin 12) ∉ A.val :=
    fun _ h => ⟨(mem_filter.mp h).2,(mem_filter.mp (mem_filter.mp h).1).2⟩
  have cap : H.card ≤ 84 := by
    by_contra! hn
    let S := (univ : Finset (Fin 12)) \ {0,1}
    have hs : S.card = 10 := by decide
    have ho : Disjoint ({1} : Finset (Fin 12)) S := by simp [S]
    have hu : ∀ A ∈ H, ({1} : Finset (Fin 12)) ⊆ A.val ∧ A.val \ {1} ⊆ S := by
      intro A ha
      refine ⟨singleton_subset_iff.mpr (hh A ha).1,?_⟩
      intro z hz
      simp [S,(show z ≠ 1 from by simpa using (mem_sdiff.mp hz).2),
        (show z ≠ 0 from fun he => (hh A ha).2 (he ▸ (mem_sdiff.mp hz).1))]
    have hit : ∀ A ∈ H, ∀ B ∈ H, ¬ Disjoint (A.val \ {1}) (B.val \ {1}) := by
      intro A ha B hb hd
      have h2 := two_inter (by decide) F hi hsh A (mem_filter.mp ha).1 B (mem_filter.mp hb).1
      have hsub : A.val ∩ B.val ⊆ ({1} : Finset (Fin 12)) := by
        intro z hz
        by_contra h
        exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp hz).1,h⟩)
          (mem_sdiff.mpr ⟨(mem_inter.mp hz).2,h⟩)
      have := card_le_card hsub
      rw [card_singleton] at this
      omega
    obtain ⟨A,hA,e,h⟩ := trace_shadow 4 4 H H {1} {1} S hs (by decide) (by simp)
      (by simp) ho ho hu hu hit
    have hle := cross_grid (n := 12) (by decide) (by decide) A hA
      (show 84 ≤ A.card by omega)
    change 126 ≤ (Finset.shadow^[2] A).card at hle
    change H.card + (Finset.shadow^[2] A).card ≤ 210 at h
    omega
  have c : (away G 1).card ≤ 66 := by
    apply pair_rank
    intro A ha B hb
    obtain ⟨hA,h1⟩ := mem_filter.mp ha
    obtain ⟨hB,h1'⟩ := mem_filter.mp hb
    have h2 := two_inter (by decide) F hi hsh A hA B hB
    have h0 : (0 : Fin 12) ∉ A.val := (mem_filter.mp hA).2
    obtain ⟨C,hC,sub,e⟩ := shift_gain F hsh 1 (mem_filter.mp hA).1 h1 h1' (by
      intro j hj
      have hx : j ≠ 0 := fun he => h0 (he ▸ hj)
      have hy : j ≠ 1 := fun he => h1 (he ▸ hj)
      omega) (by omega)
    have hc : C ∈ G := mem_filter.mpr ⟨hC,fun h => by simpa [h0] using sub h⟩
    have := two_inter (by decide) F hi hsh C hc B hB
    omega
  have e : H.card + (away G 1).card = G.card :=
    card_filter_add_card_filter_not (s := G) (fun A => 1 ∈ A.val)
  change G.card ≤ 160
  omega

theorem shifted_small (hn : 11 ≤ n) (F : ColorFamily n) (hi : IsIntersecting F)
    (hsh : IsLeftShifted F) : ∃ x, (away F x).card ≤ limit n := by
  by_cases h11 : n = 11
  · subst n
    obtain ⟨x,_,hm⟩ := exists_max_deg (by decide) F
    refine ⟨x,?_⟩
    change (F.filter fun A => x ∉ A.val).card ≤ 108
    by_contra! h
    obtain ⟨hp,_,A,ha,he,hle⟩ := single_point_shadow (by decide) F hi x
    have hs := shadow_eleven A ha (by omega)
    change _ + (Finset.shadow^[1] A).card ≤ 210 at hle
    omega
  by_cases h12 : n = 12
  · subst n; exact ⟨0,twelve_rank F hi hsh⟩
  refine ⟨⟨0,by omega⟩,?_⟩
  simp only [limit,h11,h12,↓reduceIte]
  exact triple_rank _ ⟨0,by omega⟩ (fun _ h => (mem_filter.mp h).2)
    (two_inter (by omega) F hi hsh)

end K5.Shadow
