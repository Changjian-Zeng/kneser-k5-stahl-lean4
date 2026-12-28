import K5.Schrijver.NewtonGale

namespace K5.Schrijver

/-- **General Schrijver Theorem (`SG(n, k)` is not `(n - 2k + 1)`-colorable)**:
For every `k ≥ 1`, `n ≥ 2k`, and every `(n - 2k + 1)`-coloring `χ` of the cyclic-stable `k`-subsets
of `Fin n`, there exist two disjoint cyclic-stable `k`-subsets receiving the same color. -/
theorem schrijver_chromatic_lower_bound {n k : ℕ} (_hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (χ : {S : Finset (Fin n) // S.card = k ∧ IsCyclicStable S} → Fin (n - 2 * k + 1)) :
    ∃ A B : {S : Finset (Fin n) // S.card = k ∧ IsCyclicStable S},
      Disjoint A.val B.val ∧ χ A = χ B := by
  classical
  by_contra hproper
  push Not at hproper
  let m : ℕ := n - 2 * k
  let d : ℕ := n - 2 * k + 1
  have hdm : d = m + 1 := rfl
  have hd : 1 ≤ d := by omega
  let M₀ : ℕ := ∑ r : Fin (m + 1), (n - 1).choose r.val
  have hM0_cast : (M₀ : ℤ) = ∑ r : Fin (m + 1), ((n - 1).choose r.val : ℤ) := by
    simp [M₀]
  let N : ℕ := galeRadius m n M₀
  have hN : 1 ≤ N := galeRadius_pos m n M₀
  let posSets (u : Fin d → ℤ) :
      Finset {S : Finset (Fin n) // S.card = k ∧ IsCyclicStable S} :=
    Finset.univ.filter fun A => ∀ i ∈ A.val, 0 < threshVec (m := m) u (M₀ : ℤ) i.val
  let negSets (u : Fin d → ℤ) :
      Finset {S : Finset (Fin n) // S.card = k ∧ IsCyclicStable S} :=
    Finset.univ.filter fun A => ∀ i ∈ A.val, threshVec (m := m) u (M₀ : ℤ) i.val < 0
  let Cpos (u : Fin d → ℤ) : Finset (Fin d) := (posSets u).image χ
  let Cneg (u : Fin d → ℤ) : Finset (Fin d) := (negSets u).image χ
  let Low (u : Fin d → ℤ) : Finset (Fin d) :=
    (Cpos u ∪ Cneg u).filter fun c => c.val < m
  have hadj_disj_sets : ∀ (u v : Fin d → ℤ),
      (∀ r : Fin d, (u r - v r).natAbs ≤ 1) →
      ∀ A ∈ posSets u, ∀ B ∈ negSets v, Disjoint A.val B.val := by
    intro u v hadj A hA B hB
    have hAp := (Finset.mem_filter.mp hA).2
    have hBn := (Finset.mem_filter.mp hB).2
    refine Finset.disjoint_left.mpr fun i hiA hiB => ?_
    have hpos_i : 0 < threshVec (m := m) u (M₀ : ℤ) i.val := hAp i hiA
    have hneg_i : threshVec (m := m) v (M₀ : ℤ) i.val < 0 := hBn i hiB
    have huv : evalNewton (m := m) u i.val - evalNewton (m := m) v i.val ≤ (M₀ : ℤ) := by
      rw [hM0_cast]
      exact evalNewton_sub_le u v hadj i.isLt
    have hvu : evalNewton (m := m) v i.val - evalNewton (m := m) u i.val ≤ (M₀ : ℤ) := by
      rw [hM0_cast]
      refine evalNewton_sub_le v u (fun r => ?_) i.isLt
      rw [show v r - u r = -(u r - v r) by ring, Int.natAbs_neg]
      exact hadj r
    unfold threshVec altSign at hpos_i hneg_i
    dsimp only at hpos_i hneg_i
    have hM0_nn : (0 : ℤ) ≤ (M₀ : ℤ) := Int.natCast_nonneg M₀
    by_cases hev : i.val % 2 = 0 <;> simp only [hev, ↓reduceIte] at hpos_i hneg_i
    · split_ifs at hpos_i hneg_i <;> omega
    · split_ifs at hpos_i hneg_i <;> omega
  have hadj_disj_colors : ∀ (u v : Fin d → ℤ),
      (∀ r : Fin d, (u r - v r).natAbs ≤ 1) → Disjoint (Cpos u) (Cneg v) := by
    intro u v hadj
    refine Finset.disjoint_left.mpr fun c hcP hcN => ?_
    rcases Finset.mem_image.mp hcP with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hcN with ⟨B, hB, hBA⟩
    exact hproper A B (hadj_disj_sets u v hadj A hA B hB) hBA.symm
  have hself_disj : ∀ u : Fin d → ℤ, Disjoint (Cpos u) (Cneg u) := fun u =>
    hadj_disj_colors u u (fun r => by simp)
  have hposSets_neg : ∀ u : Fin d → ℤ, posSets (fun r => -u r) = negSets u := by
    intro u
    ext A
    simp only [posSets, negSets, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall₂_congr fun i _ => ?_
    rw [threshVec_neg (m := m) u (Int.natCast_nonneg M₀) i.val]
    omega
  have hnegSets_neg : ∀ u : Fin d → ℤ, negSets (fun r => -u r) = posSets u := by
    intro u
    ext A
    simp only [posSets, negSets, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall₂_congr fun i _ => ?_
    rw [threshVec_neg (m := m) u (Int.natCast_nonneg M₀) i.val]
    omega
  have hCpos_neg : ∀ u : Fin d → ℤ, Cpos (fun r => -u r) = Cneg u := fun u => by
    simp only [Cpos, Cneg, hposSets_neg]
  have hCneg_neg : ∀ u : Fin d → ℤ, Cneg (fun r => -u r) = Cpos u := fun u => by
    simp only [Cpos, Cneg, hnegSets_neg]
  have hLow_neg : ∀ u : Fin d → ℤ, Low (fun r => -u r) = Low u := fun u => by
    simp only [Low, hCpos_neg, hCneg_neg, Finset.union_comm]
  let lab (u : Fin d → ℤ) : ℤ :=
    if h : (Low u).Nonempty then
      let c := (Low u).min' h
      if c ∈ Cpos u then ((c.val + 1 : ℕ) : ℤ) else -((c.val + 1 : ℕ) : ℤ)
    else
      (d : ℤ)
  have hbnd : ∀ u : Fin d → ℤ, (∀ r, (u r).natAbs ≤ N) →
      1 ≤ (lab u).natAbs ∧ (lab u).natAbs ≤ d := by
    intro u _
    dsimp only [lab]
    split_ifs with h hc
    · have hlt : ((Low u).min' h).val < m := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      simp only [Int.natAbs_natCast]; omega
    · have hlt : ((Low u).min' h).val < m := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      simp only [Int.natAbs_neg, Int.natAbs_natCast]; omega
    · simp only [Int.natAbs_natCast]; exact ⟨hd, le_rfl⟩
  have hantip : ∀ u : Fin d → ℤ, (∀ r, (u r).natAbs ≤ N) → (∃ r, (u r).natAbs = N) →
      lab (fun r => -u r) = -lab u := by
    intro u _ ⟨r₀, hr₀⟩
    have hex_gale : ∃ r : Fin (m + 1), galeRadius m n M₀ ≤ (u r).natAbs :=
      ⟨r₀, by omega⟩
    obtain ⟨ε, idx, hmono, halt⟩ :=
      newton_gale_alt_subseq m (L := 2 * k) (by omega) M₀ u hex_gale
    obtain ⟨⟨S, hScard, hSstab, hSpos⟩, ⟨T, hTcard, hTstab, hTneg⟩⟩ :=
      both_cyclic_stable_of_alt h2k (fun i : Fin n => threshVec (m := m) u (M₀ : ℤ) i.val)
        ε idx hmono halt
    let AS : {S : Finset (Fin n) // S.card = k ∧ IsCyclicStable S} := ⟨S, hScard, hSstab⟩
    let AT : {S : Finset (Fin n) // S.card = k ∧ IsCyclicStable S} := ⟨T, hTcard, hTstab⟩
    have hAS : AS ∈ posSets u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSpos⟩
    have hAT : AT ∈ negSets u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTneg⟩
    have hc1 : χ AS ∈ Cpos u := Finset.mem_image_of_mem χ hAS
    have hc2 : χ AT ∈ Cneg u := Finset.mem_image_of_mem χ hAT
    have hc_ne : χ AS ≠ χ AT :=
      fun h => Finset.disjoint_left.mp (hself_disj u) hc1 (h ▸ hc2)
    have hLow_ne : (Low u).Nonempty := by
      by_cases h1 : (χ AS).val < m
      · exact ⟨χ AS, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hc1, h1⟩⟩
      · have h2 : (χ AT).val < m := by
          have := (χ AS).isLt
          have := (χ AT).isLt
          have hval_ne : (χ AS).val ≠ (χ AT).val := fun h => hc_ne (Fin.ext h)
          omega
        exact ⟨χ AT, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc2, h2⟩⟩
    have hLow_neg_ne : (Low (fun r => -u r)).Nonempty := by rwa [hLow_neg]
    have hmin_eq : (Low (fun r => -u r)).min' hLow_neg_ne = (Low u).min' hLow_ne := by
      congr 1
      exact hLow_neg u
    let c := (Low u).min' hLow_ne
    have hc_union : c ∈ Cpos u ∪ Cneg u :=
      (Finset.mem_filter.mp (Finset.min'_mem (Low u) hLow_ne)).1
    dsimp only [lab]
    simp only [hLow_neg_ne, hLow_ne, ↓reduceDIte]
    rw [hmin_eq, hCpos_neg]
    change (if c ∈ Cneg u then ((c.val + 1 : ℕ) : ℤ) else -((c.val + 1 : ℕ) : ℤ)) =
      -(if c ∈ Cpos u then ((c.val + 1 : ℕ) : ℤ) else -((c.val + 1 : ℕ) : ℤ))
    by_cases hcp : c ∈ Cpos u
    · have hcn : c ∉ Cneg u := Finset.disjoint_left.mp (hself_disj u) hcp
      simp [hcp, hcn]
    · have hcn : c ∈ Cneg u := by
        rcases Finset.mem_union.mp hc_union with hp | hn
        · exact (hcp hp).elim
        · exact hn
      simp [hcp, hcn]
  obtain ⟨u, v, hu, _, hadj, hsum⟩ := cubical_tucker_lemma hd hN lab hbnd hantip
  have hExtractNeg : ∀ w : Fin d → ℤ, lab w < 0 →
      ∃ c ∈ Cneg w, lab w = -((c.val + 1 : ℕ) : ℤ) ∧ c.val < m := by
    intro w hw
    dsimp only [lab] at hw ⊢
    by_cases h : (Low w).Nonempty
    · simp only [h, ↓reduceDIte] at hw ⊢
      let c := (Low w).min' h
      have hc_mem := Finset.min'_mem (Low w) h
      have hc_lt : c.val < m := (Finset.mem_filter.mp hc_mem).2
      have hc_un : c ∈ Cpos w ∪ Cneg w := (Finset.mem_filter.mp hc_mem).1
      by_cases hcp : c ∈ Cpos w
      · simp only [c, hcp, ↓reduceIte] at hw; omega
      · have hcn : c ∈ Cneg w := by
          rcases Finset.mem_union.mp hc_un with hp | hn
          · exact (hcp hp).elim
          · exact hn
        refine ⟨c, hcn, ?_, hc_lt⟩
        simp [c, hcp]
    · simp only [h, ↓reduceDIte] at hw; omega
  have hExtractPos : ∀ z : Fin d → ℤ, 0 < lab z → (lab z).natAbs < d →
      ∃ c ∈ Cpos z, lab z = ((c.val + 1 : ℕ) : ℤ) := by
    intro z hz hlt_d
    dsimp only [lab] at hz hlt_d ⊢
    by_cases h : (Low z).Nonempty
    · simp only [h, ↓reduceDIte] at hz hlt_d ⊢
      let c := (Low z).min' h
      by_cases hcp : c ∈ Cpos z
      · refine ⟨c, hcp, ?_⟩
        simp [c, hcp]
      · simp only [c, hcp, ↓reduceIte] at hz; omega
    · simp only [h, ↓reduceDIte, Int.natAbs_natCast] at hlt_d; omega
  have hContra : ∀ z w : Fin d → ℤ, (∀ r, (z r - w r).natAbs ≤ 1) →
      0 < lab z → lab z + lab w = 0 → False := by
    intro z w hzw_adj hz hzw_sum
    have hw : lab w < 0 := by omega
    obtain ⟨c, hcn, hlab_w, hc_lt⟩ := hExtractNeg w hw
    have hlab_z : lab z = ((c.val + 1 : ℕ) : ℤ) := by omega
    have hlt_d : (lab z).natAbs < d := by rw [hlab_z, Int.natAbs_natCast]; omega
    obtain ⟨c', hcp, hlab_z'⟩ := hExtractPos z hz hlt_d
    have hcc : c' = c := Fin.ext (by omega)
    rw [hcc] at hcp
    exact Finset.disjoint_left.mp (hadj_disj_colors z w hzw_adj) hcp hcn
  have hnz : lab u ≠ 0 := by
    have := (hbnd u hu).1; omega
  by_cases hpos_u : 0 < lab u
  · exact hContra u v hadj hpos_u hsum
  · have hpos_v : 0 < lab v := by omega
    have hadj_vu : ∀ r, (v r - u r).natAbs ≤ 1 := fun r => by
      rw [show v r - u r = -(u r - v r) by ring, Int.natAbs_neg]
      exact hadj r
    exact hContra v u hadj_vu hpos_v (by omega)

end K5.Schrijver
