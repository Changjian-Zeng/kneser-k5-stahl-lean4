import K5.LabelBase

/-! Counting distinct signed labels via seven levels. -/

namespace K5.Pattern4
open Finset

structure Safe {m t : ℕ} (D : ℕ) (C : Finset (Pair m)) (f : Pair m → Label t)
    (r : Pair m → ℕ) : Prop where
  range : ∀ z ∈ C, 1 ≤ r z ∧ r z ≤ 7
  same : ∀ z ∈ C, ∀ y ∈ C, r z = r y → f z = f y
  rev : ∀ z ∈ C, ∀ y ∈ C, (f z).rev ≠ f y
  nonempty : ∀ z ∈ C, (f z).supp.Nonempty
  low : ∀ z ∈ C, r z ≤ 5 → r z ≠ 3 → D+1 ≤ (f z).supp.card
  high : ∀ z ∈ C, 6 ≤ r z → (f z).kind ≠ 9 → D+2 ≤ (f z).supp.card
  endpoints : ∀ z ∈ C, ∀ y ∈ C, 6 ≤ r z → 6 ≤ r y → f z ≠ f y →
    D+3 ≤ ((f z).supp ∪ (f y).supp).card
  augment : ∀ z ∈ C, ∀ y ∈ C, (r z = 3 ∨ r z = 5) →
    ((f z).supp.card < D+1 ∨ r z = 5) → 6 ≤ r y → (f y).kind = 9 →
    D+2 ≤ ((f z).supp ∪ (f y).supp).card

variable {m t D : ℕ} {C : Finset (Pair m)} {f : Pair m → Label t} {r : Pair m → ℕ}

private theorem by_level {U : Finset (Label t)} (hsub : U ⊆ C.image f)
    (k : ℕ) (s : Pair m → ℕ)
    (hr : ∀ z ∈ C, f z ∈ U → 1 ≤ s z ∧ s z ≤ k)
    (hs : ∀ z ∈ C, f z ∈ U → ∀ y ∈ C, f y ∈ U → s z = s y → f z = f y) :
    U.card ≤ k := by
  have hpre (a : ↥U) : ∃ z ∈ C, f z = a.val := mem_image.mp (hsub a.property)
  choose g hmem he using hpre
  have hgu (a : ↥U) : f (g a) ∈ U := (he a).symm ▸ a.property
  have card : (univ : Finset ↥U).card ≤ (Finset.Icc 1 k).card := by
    apply card_le_card_of_injOn (fun a => s (g a))
    · exact fun a _ => mem_Icc.mpr (hr _ (hmem a) (hgu a))
    · intro a _ b _ h
      exact Subtype.ext ((he a).symm.trans
        ((hs _ (hmem a) (hgu a) _ (hmem b) (hgu b) h).trans (he b)))
  simpa [Nat.card_Icc] using card

/-- Test Hall's condition before projection, allowing one nonempty
support to lose all but one of its coordinates. -/
theorem Safe.ok (hd : 4 ≤ D) (h : Safe D C f r) :
    (∀ j ∈ C.image f, j.rev ∉ C.image f) ∧
    (∀ U ⊆ C.image f, U.Nonempty →
      U.card = 1 ∧ (U.biUnion Label.supp).Nonempty ∨
        U.card+(D-4) ≤ (U.biUnion Label.supp).card) := by
  constructor
  · intro j hj hj'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨y,hy,he⟩ := mem_image.mp hj'
    exact h.rev _ hz _ hy he.symm
  intro U hsub hu
  by_cases h1 : U.card = 1
  · obtain ⟨j,hj⟩ := hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hsub hj)
    exact Or.inl ⟨h1,(h.nonempty z hz).mono (subset_biUnion_of_mem _ hj)⟩
  right
  let V := U.biUnion Label.supp
  change U.card+(D-4) ≤ V.card
  have sub (z) (hz : f z ∈ U) : (f z).supp ⊆ V := subset_biUnion_of_mem _ hz
  have pair (z) (hz : f z ∈ U) (y) (hy : f y ∈ U) :
      ((f z).supp ∪ (f y).supp).card ≤ V.card :=
    card_le_card (union_subset (sub z hz) (sub y hy))
  have b7 : U.card ≤ 7 := by
    exact by_level hsub 7 r (fun z hz _ => h.range z hz)
      (fun z hz _ y hy _ => h.same _ hz _ hy)
  by_contra! hbad
  have hh (z) (hz : z ∈ C) (uz : f z ∈ U) (y) (hy : y ∈ C) (uy : f y ∈ U)
      (rz : 6 ≤ r z) (ry : 6 ≤ r y) : f z = f y := by
    by_contra he
    have := (h.endpoints _ hz _ hy rz ry he).trans (pair _ uz _ uy)
    omega
  have b6 : U.card ≤ 6 := by
    refine by_level hsub 6 (fun z => min (r z) 6)
      (fun z hz _ => ⟨le_min (h.range z hz).1 (by decide),min_le_right _ _⟩) ?_
    intro z hz uz y hy uy he
    by_cases e : r z = r y
    · exact h.same _ hz _ hy e
    exact hh _ hz uz _ hy uy (by omega) (by omega)
  have diff (y) (hy : y ∈ C) (uy : f y ∈ U) (ry : 6 ≤ r y) : (f y).kind = 9 := by
    by_contra he
    have := (h.high _ hy ry he).trans (card_le_card (sub _ uy))
    omega
  have excluded (z) (hz : z ∈ C) (uz : f z ∈ U) (y) (hy : y ∈ C) (uy : f y ∈ U)
      (ry : 6 ≤ r y) (rz : r z = 3 ∨ r z = 5)
      (hc : (f z).supp.card < D+1 ∨ r z = 5) : False := by
    have := (h.augment _ hz _ hy rz hc ry (diff y hy uy ry)).trans (pair _ uz _ uy)
    omega
  have b5 : U.card ≤ 5 := by
    refine by_level hsub 5 (fun z => min (r z) 5)
      (fun z hz _ => ⟨le_min (h.range z hz).1 (by decide),min_le_right _ _⟩) ?_
    intro z hz uz y hy uy he
    by_cases e : r z = r y
    · exact h.same _ hz _ hy e
    by_cases rz : 6 ≤ r z
    · by_cases ry : 6 ≤ r y
      · exact hh _ hz uz _ hy uy rz ry
      exact (excluded _ hy uy _ hz uz rz (by omega) (Or.inr (by omega))).elim
    exact (excluded _ hz uz _ hy uy (by omega) (by omega) (Or.inr (by omega))).elim
  have small (z) (hz : z ∈ C) (uz : f z ∈ U) : r z = 3 ∨ 6 ≤ r z := by
    by_contra! hn
    have := (h.low _ hz (by omega) hn.1).trans (card_le_card (sub _ uz))
    omega
  have b1 : U.card ≤ 1 := by
    refine by_level hsub 1 (fun _ => 1) (fun _ _ _ => ⟨le_rfl,le_rfl⟩) ?_
    intro z hz uz y hy uy _
    rcases small _ hz uz with rz|rz <;> rcases small _ hy uy with ry|ry
    · exact h.same _ hz _ hy (rz.trans ry.symm)
    · exact (excluded _ hz uz _ hy uy ry (Or.inl rz)
        (Or.inl ((card_le_card (sub _ uz)).trans_lt (by omega)))).elim
    · exact (excluded _ hy uy _ hz uz rz (Or.inl ry)
        (Or.inl ((card_le_card (sub _ uy)).trans_lt (by omega)))).elim
    · exact hh _ hz uz _ hy uy rz ry
  have := card_pos.mpr hu
  omega

end K5.Pattern4
