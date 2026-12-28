import K5.Cross
import K5.Ranks
import K5.Shifting

namespace K5.Shadow
open Cap Finset
variable {n : ℕ}

/-- Two sets of four-traces that cross-intersect cannot both be larger than a star. -/
theorem cross_cap (hn : 11 ≤ n) (hu : n ≤ 60) (hr : CrossRow n)
    (X Y : ColorFamily n) (i j : Fin n) (hij : i ≠ j)
    (hX : ∀ A ∈ X, i ∈ A.val ∧ j ∉ A.val)
    (hY : ∀ B ∈ Y, j ∈ B.val ∧ i ∉ B.val)
    (hit : ∀ A ∈ X, ∀ B ∈ Y, ¬ Disjoint (A.val \ {i}) (B.val \ {j}))
    (hy : (n-3).choose 3 ≤ Y.card) : X.card ≤ (n-3).choose 3 := by
  let S := (univ : Finset (Fin n)) \ {i,j}
  have hS : S.card = n-2 := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [hij]
  have ho : Disjoint ({i} : Finset (Fin n)) S := by simp [S]
  have ho' : Disjoint ({j} : Finset (Fin n)) S := by simp [S]
  obtain ⟨A,hA,he,h⟩ := trace_shadow 4 4 X Y {i} {j} S hS (by omega) (by simp) (by simp)
    ho ho' (by
      intro B hb
      refine ⟨singleton_subset_iff.mpr (hX B hb).1, ?_⟩
      intro z hz
      simp [S, (show z ≠ i from by simpa using (mem_sdiff.mp hz).2),
        (show z ≠ j from fun he => (hX B hb).2 (he ▸ (mem_sdiff.mp hz).1))])
    (by
      intro B hb
      refine ⟨singleton_subset_iff.mpr (hY B hb).1, ?_⟩
      intro z hz
      simp [S, (show z ≠ j from by simpa using (mem_sdiff.mp hz).2),
        (show z ≠ i from fun he => (hY B hb).2 (he ▸ (mem_sdiff.mp hz).1))]) hit
  rw [show n-2-4 = n-6 by omega] at hA h
  have hh := hr A hA (by omega)
  have heq : (n-2).choose 4 = (n-3).choose 3 + (n-3).choose 4 := by
    rw [show n-2 = (n-3).succ by omega, Nat.choose_succ_succ]
  omega

def away (F : ColorFamily n) (i : Fin n) := F.filter (fun A => i ∉ A.val)

theorem hit_of_inter {F : ColorFamily n} (hi : IsIntersecting F)
    {A B : Vertex n} (hA : A ∈ F) (hB : B ∈ F) : ¬ Disjoint A.val B.val := by
  intro hd
  have he := hi hA hB hd
  subst B
  exact (show A.val.card ≠ 0 by rw [A.property]; decide) (by simp [disjoint_self.mp hd])

/-- A shift cannot jump from many exceptions at every point to very few
exceptions at the new centre. Both exclusive links would exceed a star. -/
theorem no_jump {a : ℕ} (hn : 11 ≤ n) (hu : n ≤ 60) (hr : CrossRow n)
    (ha : a ≤ n-4) (i j : Fin n) (hij : i ≠ j)
    (F : ColorFamily n) (hi : IsIntersecting F)
    (hg : ∀ x, limit n < (away F x).card) :
    a < (away (shiftFamily i j F) i).card := by
  by_contra! he
  have hgap : (n-3).choose 3 + (n-4) ≤ limit n := by
    have g : ∀ i : Fin 61, 11 ≤ i.val → (i.val-3).choose 3 + (i.val-4) ≤ limit i.val := by decide +kernel
    exact g ⟨n,by omega⟩ hn
  let X := (away F j).filter fun A => i ∈ A.val
  let Y := (away F i).filter fun A => j ∈ A.val
  have big (x y : Fin n) (hxy : (x=i ∧ y=j) ∨ (x=j ∧ y=i)) :
      (n-3).choose 3 < ((away F y).filter fun A => x ∈ A.val).card := by
    have hsub : ((away F y).filter fun A => x ∉ A.val) ⊆ away (shiftFamily i j F) i := by
      intro A hA
      obtain ⟨h1,hx⟩ := mem_filter.mp hA
      obtain ⟨hf,hy⟩ := mem_filter.mp h1
      have hbi : i ∉ A.val := by rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
      have hbj : j ∉ A.val := by rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
      exact mem_filter.mpr ⟨(mem_shiftFamily_neither F hbi hbj).mpr hf,hbi⟩
    have hsum := card_filter_add_card_filter_not (s := away F y) (fun A => x ∈ A.val)
    have hle := card_le_card hsub
    have := hg y
    omega
  have hX : ∀ A ∈ X, i ∈ A.val ∧ j ∉ A.val := fun A h =>
    ⟨(mem_filter.mp h).2,(mem_filter.mp (mem_filter.mp h).1).2⟩
  have hY : ∀ B ∈ Y, j ∈ B.val ∧ i ∉ B.val := fun B h =>
    ⟨(mem_filter.mp h).2,(mem_filter.mp (mem_filter.mp h).1).2⟩
  refine (big i j (Or.inl ⟨rfl,rfl⟩)).not_ge
    (cross_cap hn hu hr X Y i j hij hX hY ?_ (big j i (Or.inr ⟨rfl,rfl⟩)).le)
  intro A hA B hB hd
  apply hit_of_inter hi (mem_filter.mp (mem_filter.mp hA).1).1
    (mem_filter.mp (mem_filter.mp hB).1).1
  refine disjoint_left.mpr fun z hz hz' => disjoint_left.mp hd (mem_sdiff.mpr ⟨hz,?_⟩)
    (mem_sdiff.mpr ⟨hz',?_⟩)
  · exact notMem_singleton.mpr fun e => (hY B hB).2 (e ▸ hz')
  · exact notMem_singleton.mpr fun e => (hX A hA).2 (e ▸ hz)

end K5.Shadow
