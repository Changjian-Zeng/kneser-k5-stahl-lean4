import K5.ShiftRank
import K5.NumericCredit

namespace K5
open Shadow Cap Finset

/-- If the size exceeds a tabulated cutoff, the number of exceptions
at every point lies either below the cut or strictly above the rank bound.
A shift cannot cross the forbidden interval. -/
theorem diversity {n a : ℕ} (hn : 11 ≤ n) (hu : n ≤ 31)
    (ha : 0 < price n a) (F : ColorFamily n) (hi : IsIntersecting F)
    (hg : ∀ x, a < (away F x).card) :
    F.card + price n a ≤ (n-1).choose 4 := by
  by_contra! hl
  have hlarge : ∀ x, limit n < (away F x).card := by
    intro x
    by_contra! h
    obtain ⟨hp,_,A,hA,e,hc⟩ := single_point_shadow (by omega) F hi x
    have hx := hg x
    unfold away at h hx
    have := grid hn hu A hA a ha (by omega) (by omega)
    omega
  by_cases sh : IsLeftShifted F
  · obtain ⟨x,hx⟩ := shifted_small hn F hi sh
    exact (hlarge x).not_ge hx
  unfold IsLeftShifted at sh
  push Not at sh
  obtain ⟨i,j,hij,ne⟩ := sh
  have haa : a ≤ n-4 := by
    have := cuts ha
    simp at this
    omega
  have hg' : ∀ x, a < (away (shiftFamily i j F) x).card := by
    intro x
    by_cases hx : x = i
    · subst x; exact no_jump hn (by omega) (cross_grid hn hu) haa i j hij.ne F hi hlarge
    exact (hg x).trans_le (outside_le_shiftFamily_of_ne hx F)
  have h := diversity hn hu ha _ (shiftFamily_isIntersecting i j F hi) hg'
  rw [shiftFamily_card] at h
  omega
termination_by familyWeight F
decreasing_by exact shiftFamily_weight_lt hij F ne

theorem profile : Numeric.Profile := by
  intro n a hn hu ha F hi
  by_cases h : ∃ x : Fin n, (F.filter fun A => x ∉ A.val).card ≤ a
  · exact Or.inl h
  push Not at h
  have he : Numeric.loss n a ≤ price n a := by
    unfold price
    split_ifs with h1 h2 h3
    · rw [h1.1,h1.2]; decide
    · rw [h2.1,h2.2]; decide
    · rw [h3.1,h3.2]; decide
    · exact le_rfl
  exact Or.inr ((Nat.add_le_add_left he _).trans (diversity hn hu (ha.trans_le he) F hi h))

theorem ekr_family {n : ℕ} (hn : 10 ≤ n) (F : ColorFamily n) (hi : IsIntersecting F) :
    F.card ≤ (n-1).choose 4 := by
  let G := F.image Subtype.val
  have hG : (G : Set (Finset (Fin n))).Intersecting := by
    intro A hA B hB
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hA
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hB
    exact hit_of_inter hi hx hy
  have hs : (G : Set (Finset (Fin n))).Sized 5 := by
    intro A h
    obtain ⟨X,_,rfl⟩ := mem_image.mp h
    exact X.property
  have he := erdos_ko_rado hG hs (by omega)
  rwa [show G.card = F.card from card_image_of_injOn Subtype.val_injective.injOn] at he

theorem cap11 (F : ColorFamily 11) (hi : IsIntersecting F) (a : ℕ)
    (ha : ∀ x : Fin 11, a ≤ (F.filter fun A => x ∉ A.val).card) :
    F.card + (if 3 ≤ a then 9 else if 2 ≤ a then 7 else if 1 ≤ a then 4 else 0) ≤ 210 := by
  split_ifs
  · exact diversity (a:=2) (by decide) (by decide) (by decide) F hi (fun x => by
      unfold away; have := ha x; omega)
  · exact diversity (a:=1) (by decide) (by decide) (by decide) F hi (fun x => by
      unfold away; have := ha x; omega)
  · exact diversity (a:=0) (by decide) (by decide) (by decide) F hi (fun x => by
      unfold away; have := ha x; omega)
  · exact ekr_family (by decide) F hi

theorem cap12 (F : ColorFamily 12) (hi : IsIntersecting F) (a : ℕ)
    (ha : ∀ x : Fin 12, a ≤ (F.filter fun A => x ∉ A.val).card) :
    F.card + (if 9 ≤ a then 42 else if 8 ≤ a then 37 else if 3 ≤ a then 28
      else if 2 ≤ a then 23 else if 1 ≤ a then 14 else 0) ≤ 330 := by
  split_ifs
  · exact diversity (a:=8) (by decide) (by decide) (by decide) F hi (fun x => by
      unfold away; have := ha x; omega)
  · exact diversity (a:=7) (by decide) (by decide) (by decide) F hi (fun x => by
      unfold away; have := ha x; omega)
  · exact diversity (a:=2) (by decide) (by decide) (by decide) F hi (fun x => by
      unfold away; have := ha x; omega)
  · exact diversity (a:=1) (by decide) (by decide) (by decide) F hi (fun x => by
      unfold away; have := ha x; omega)
  · exact diversity (a:=0) (by decide) (by decide) (by decide) F hi (fun x => by
      unfold away; have := ha x; omega)
  · exact ekr_family (by decide) F hi

end K5
