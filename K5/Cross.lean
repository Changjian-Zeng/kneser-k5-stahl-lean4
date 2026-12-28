import K5.Colex

namespace K5.Shadow

theorem trace_shadow {n m : ℕ} (u v : ℕ)
    (F₁ F₂ : ColorFamily n) (C₁ C₂ S : Finset (Fin n))
    (hS : S.card = m) (huv : u + v ≤ m)
    (hu1 : C₁.card + u = 5) (hv2 : C₂.card + v = 5)
    (_hd1 : Disjoint C₁ S) (_hd2 : Disjoint C₂ S)
    (hc1 : ∀ A ∈ F₁, C₁ ⊆ A.val ∧ A.val \ C₁ ⊆ S)
    (hc2 : ∀ B ∈ F₂, C₂ ⊆ B.val ∧ B.val \ C₂ ⊆ S)
    (hhit : ∀ A ∈ F₁, ∀ B ∈ F₂, ¬ Disjoint (A.val \ C₁) (B.val \ C₂)) :
    ∃ 𝒜 : Finset (Finset (Fin m)),
      (𝒜 : Set (Finset (Fin m))).Sized (m - v) ∧
      𝒜.card = F₂.card ∧
      F₁.card + (Finset.shadow^[(m - v) - u] 𝒜).card ≤ m.choose u := by
  classical
  let e : ↥S ≃ Fin m := Finset.equivFinOfCardEq hS
  let φ : Fin m ↪ Fin n :=
    ⟨fun i => (e.symm i).val, fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  let pull : Finset (Fin n) → Finset (Fin m) :=
    fun X => Finset.univ.filter fun i => φ i ∈ X
  have pull_map : ∀ {X : Finset (Fin n)}, X ⊆ S → (pull X).map φ = X := by
    intro X hXS
    ext x
    simp only [pull, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      have hxS : x ∈ S := hXS hx
      refine ⟨e ⟨x, hxS⟩, ?_, ?_⟩
      · change (e.symm (e ⟨x, hxS⟩)).val ∈ X
        rw [Equiv.symm_apply_apply]
        exact hx
      · change (e.symm (e ⟨x, hxS⟩)).val = x
        rw [Equiv.symm_apply_apply]
  have pull_card : ∀ {X : Finset (Fin n)}, X ⊆ S → (pull X).card = X.card := by
    intro X hXS
    calc
      (pull X).card = ((pull X).map φ).card := (Finset.card_map φ).symm
      _ = X.card := by rw [pull_map hXS]
  have pull_inj : ∀ {X Y : Finset (Fin n)}, X ⊆ S → Y ⊆ S → pull X = pull Y → X = Y := by
    intro X Y hX hY heq
    rw [← pull_map hX, ← pull_map hY, heq]
  have pull_disj : ∀ {X Y : Finset (Fin n)},
      X ⊆ S → Y ⊆ S → Disjoint (pull X) (pull Y) → Disjoint X Y := by
    intro X Y hX hY hd
    rw [← pull_map hX, ← pull_map hY]
    exact (Finset.disjoint_map φ).mpr hd
  let G' : Finset (Finset (Fin m)) := F₁.image fun A => pull (A.val \ C₁)
  let 𝒜 : Finset (Finset (Fin m)) := F₂.image fun B => (pull (B.val \ C₂))ᶜ
  have hG_card : G'.card = F₁.card := by
    apply Finset.card_image_of_injOn
    intro A₁ hA₁ A₂ hA₂ heq
    have hdiff := pull_inj (hc1 A₁ hA₁).2 (hc1 A₂ hA₂).2 heq
    apply Subtype.ext
    rw [← Finset.union_sdiff_of_subset (hc1 A₁ hA₁).1,
        ← Finset.union_sdiff_of_subset (hc1 A₂ hA₂).1, hdiff]
  have h𝒜_card : 𝒜.card = F₂.card := by
    apply Finset.card_image_of_injOn
    intro B₁ hB₁ B₂ hB₂ heq
    have heq' : pull (B₁.val \ C₂) = pull (B₂.val \ C₂) := compl_inj_iff.mp heq
    have hdiff := pull_inj (hc2 B₁ hB₁).2 (hc2 B₂ hB₂).2 heq'
    apply Subtype.ext
    rw [← Finset.union_sdiff_of_subset (hc2 B₁ hB₁).1,
        ← Finset.union_sdiff_of_subset (hc2 B₂ hB₂).1, hdiff]
  have h𝒜_sized : (𝒜 : Set (Finset (Fin m))).Sized (m - v) := by
    intro W hW
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hW
    rw [Finset.card_compl, Fintype.card_fin, pull_card (hc2 B hB).2,
      Finset.card_sdiff_of_subset (hc2 B hB).1, B.property]
    omega
  have hG_pow : G' ⊆ (Finset.univ : Finset (Fin m)).powersetCard u := by
    intro U hU
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [pull_card (hc1 A hA).2, Finset.card_sdiff_of_subset (hc1 A hA).1, A.property]
    omega
  have hsh_pow : (Finset.shadow^[(m - v) - u] 𝒜) ⊆
      (Finset.univ : Finset (Fin m)).powersetCard u := by
    intro U hU
    rw [Finset.mem_shadow_iterate_iff_exists_sdiff] at hU
    obtain ⟨W, hW, hUW, hdiff⟩ := hU
    have hWcard : W.card = m - v := h𝒜_sized hW
    have hUcard := Finset.card_sdiff_add_card_eq_card hUW
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    omega
  have hdisj : Disjoint G' (Finset.shadow^[(m - v) - u] 𝒜) := by
    refine Finset.disjoint_left.mpr fun U hUG hUS => ?_
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hUG
    rw [Finset.mem_shadow_iterate_iff_exists_sdiff] at hUS
    obtain ⟨W, hW, hUW, _⟩ := hUS
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hW
    have hd_pull : Disjoint (pull (A.val \ C₁)) (pull (B.val \ C₂)) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 => (Finset.mem_compl.mp (hUW hi1)) hi2
    have hd_diff : Disjoint (A.val \ C₁) (B.val \ C₂) :=
      pull_disj (hc1 A hA).2 (hc2 B hB).2 hd_pull
    exact hhit A hA B hB hd_diff
  refine ⟨𝒜, h𝒜_sized, h𝒜_card, ?_⟩
  rw [← hG_card, ← Finset.card_union_of_disjoint hdisj]
  have hsub : G' ∪ Finset.shadow^[(m - v) - u] 𝒜 ⊆
      (Finset.univ : Finset (Fin m)).powersetCard u :=
    Finset.union_subset hG_pow hsh_pow
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Universal cross-intersection complement-shadow bound on an `m`-element subset `S`.
If every member of `F₁` (`C₁` plus `u` points in `S`) hits every member of `F₂`
(`C₂` plus `v` points in `S`), with `C₁, C₂, S` pairwise disjoint and `u + v ≤ m`,
then `F₂` induces a family `𝒜` of `(m - v)`-subsets of `Fin m` of size `F₂.card`
such that `F₁.card + (∂^[(m - v) - u] 𝒜).card ≤ m.choose u`. -/
theorem family_cross_shadow {n m : ℕ} (u v : ℕ)
    (F₁ F₂ : ColorFamily n) (C₁ C₂ S : Finset (Fin n))
    (hS : S.card = m) (huv : u + v ≤ m)
    (hu1 : C₁.card + u = 5) (hv2 : C₂.card + v = 5)
    (hd1 : Disjoint C₁ S) (hd2 : Disjoint C₂ S) (hd12 : Disjoint C₁ C₂)
    (hc1 : ∀ A ∈ F₁, C₁ ⊆ A.val ∧ A.val \ C₁ ⊆ S)
    (hc2 : ∀ B ∈ F₂, C₂ ⊆ B.val ∧ B.val \ C₂ ⊆ S)
    (hhit : ∀ A ∈ F₁, ∀ B ∈ F₂, ¬ Disjoint A.val B.val) :
    ∃ 𝒜 : Finset (Finset (Fin m)),
      (𝒜 : Set (Finset (Fin m))).Sized (m - v) ∧
      𝒜.card = F₂.card ∧
      F₁.card + (Finset.shadow^[(m - v) - u] 𝒜).card ≤ m.choose u := by
  refine trace_shadow u v F₁ F₂ C₁ C₂ S hS huv hu1 hv2 hd1 hd2 hc1 hc2 ?_
  intro A hA B hB hd_diff
  apply hhit A hA B hB
  rw [← Finset.union_sdiff_of_subset (hc1 A hA).1,
      ← Finset.union_sdiff_of_subset (hc2 B hB).1]
  refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hd12, ?_⟩,
    Finset.disjoint_union_right.mpr ⟨?_, hd_diff⟩⟩
  · exact hd1.mono_right (hc2 B hB).2
  · exact (hd2.mono_right (hc1 A hA).2).symm

/-- Sum of point degrees in any 5-uniform family equals `5 * F.card`. -/
theorem sum_deg_eq_five_mul {k : ℕ} (F : ColorFamily k) :
    (∑ x : Fin k, (F.filter fun A => x ∈ A.val).card) = 5 * F.card := by
  calc
    ∑ x : Fin k, (F.filter fun A => x ∈ A.val).card
      = ∑ x : Fin k, ∑ A ∈ F, if x ∈ A.val then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
    _ = ∑ A ∈ F, ∑ x : Fin k, if x ∈ A.val then 1 else 0 := Finset.sum_comm
    _ = ∑ A ∈ F, A.val.card := by
        refine Finset.sum_congr rfl fun A _ => ?_
        simp
    _ = ∑ _A ∈ F, 5 := Finset.sum_congr rfl fun A _ => A.property
    _ = 5 * F.card := by simp [Nat.mul_comm]

/-- Pick a maximum-degree point `x` in `Fin k` (`1 ≤ k`). -/
theorem exists_max_deg {k : ℕ} (hk : 1 ≤ k) (F : ColorFamily k) :
    ∃ x : Fin k,
      (∀ y : Fin k, (F.filter fun A => y ∈ A.val).card ≤ (F.filter fun A => x ∈ A.val).card) ∧
      5 * F.card ≤ k * (F.filter fun A => x ∈ A.val).card := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let deg : Fin k → ℕ := fun y => (F.filter fun A => y ∈ A.val).card
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image Finset.univ deg hne
  refine ⟨x, fun y => hmax y (Finset.mem_univ y), ?_⟩
  rw [← sum_deg_eq_five_mul F]
  calc
    ∑ y : Fin k, deg y ≤ ∑ _y : Fin k, deg x :=
      Finset.sum_le_sum fun y _ => hmax y (Finset.mem_univ y)
    _ = k * deg x := by simp

/-- Single-point Kruskal-Katona decomposition for an intersecting 5-family `F` around `x`. -/
theorem single_point_shadow {k : ℕ} (hk : 10 ≤ k) (F : ColorFamily k)
    (hi : IsIntersecting F) (x : Fin k) :
    let h := (F.filter fun A => x ∈ A.val).card
    let a := (F.filter fun A => x ∉ A.val).card
    F.card = h + a ∧ a ≤ (k - 1).choose 5 ∧
    ∃ 𝒜 : Finset (Finset (Fin (k - 1))),
      (𝒜 : Set (Finset (Fin (k - 1)))).Sized (k - 6) ∧
      𝒜.card = a ∧
      h + (Finset.shadow^[(k - 6) - 4] 𝒜).card ≤ (k - 1).choose 4 := by
  classical
  dsimp only
  have hpart := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A.val)
  let S := (Finset.univ : Finset (Fin k)) \ {x}
  have hS : S.card = k - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  let F₁ := F.filter fun A => x ∈ A.val
  let F₂ := F.filter fun A => x ∉ A.val
  have ha_le : F₂.card ≤ (k - 1).choose 5 := by
    have hb : F₂.card ≤ (S.powersetCard 5).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro B hB
      have hbx : x ∉ B.val := (Finset.mem_filter.mp hB).2
      refine Finset.mem_powersetCard.mpr ⟨?_, B.property⟩
      intro z hz
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, Finset.notMem_singleton.mpr fun e => hbx (e ▸ hz)⟩
    rw [Finset.card_powersetCard, hS] at hb
    exact hb
  have hcross := family_cross_shadow 4 5 F₁ F₂ {x} ∅ S hS (by omega) (by simp) (by simp)
    Finset.disjoint_sdiff (by simp) (by simp)
    (fun A hA => ⟨Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hA).2,
      Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _)⟩)
    (fun B hB => ⟨Finset.empty_subset _, by
      rw [Finset.sdiff_empty]
      intro z hz
      have hbx := (Finset.mem_filter.mp hB).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, Finset.notMem_singleton.mpr fun e => hbx (e ▸ hz)⟩⟩)
    (fun A hA B hB hd => by
      have heq := hi (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hd
      exact (Finset.mem_filter.mp hB).2 (heq ▸ (Finset.mem_filter.mp hA).2))
  obtain ⟨𝒜, hsz, hcard, hle⟩ := hcross
  rw [show k - 1 - 5 = k - 6 by omega] at hsz hle
  exact ⟨hpart.symm, ha_le, 𝒜, hsz, hcard, hle⟩
end K5.Shadow
