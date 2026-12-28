import K5.Levels

/-! Difference labels from complementary columns. -/

namespace K5.Pattern4
open Finset
variable {m t D : ℕ}

def IsDiff (p : Pattern4 m t D) (X Y : Finset (Fin m)) (j : Label t) : Prop :=
  (j = diff (p.a X) (p.a Y) ∧ p.Fixed X I ∧ p.Fixed Y I ∧ p.a X ≠ p.a Y) ∨
  (j = diff (p.b X) (p.b Y) ∧ p.Fixed X J ∧ p.Fixed Y J ∧ p.b X ≠ p.b Y)

variable {p : Pattern4 m t D} {X Y Z : Finset (Fin m)} {j : Label t}

theorem IsDiff.kind (h : p.IsDiff X Y j) : j.kind = 9 := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl

theorem diff_nonempty {A B : Finset (Fin t)} (h : A ≠ B) : (diff A B).supp.Nonempty := by
  by_contra! hn
  apply h
  ext i
  have hg : i ∉ (diff A B).supp := by simp [hn]
  simp only [diff,Label.supp,mem_union,mem_sdiff] at hg
  tauto

theorem IsDiff.nonempty (h : p.IsDiff X Y j) : j.supp.Nonempty := by
  rcases h with ⟨rfl,_,_,he⟩|⟨rfl,_,_,he⟩ <;> exact diff_nonempty he

theorem IsDiff.swap (h : p.IsDiff X Y j) : p.IsDiff Y X j.rev := by
  rcases h with ⟨rfl,hx,hy,he⟩|⟨rfl,hx,hy,he⟩
  · exact Or.inl ⟨(diff_rev he).symm,hy,hx,he.symm⟩
  · exact Or.inr ⟨(diff_rev he).symm,hy,hx,he.symm⟩

theorem fixed_inherit {K : Finset (Fin 4)} (hf : p.Fixed X K)
    (hz : Z ⊆ X) (hc : 3 ≤ Z.card) (hk : K.card = 2) : p.Q Z K = p.Q X K := by
  refine eq_of_subset_of_card_le (p.qmono hz) ?_
  rw [show (p.Q X K).card = _ from hf]
  exact p.qmin (by omega)

theorem IsDiff.left (h : p.IsDiff X Y j) (hh : p.High X Y) (hz : Z ⊆ X) (hc : 3 ≤ Z.card) :
    D+2 ≤ (p.recSet Z ∪ j.supp).card := by
  have hd := hh.1.mono_left hz
  rcases h with ⟨rfl,hx,_⟩|⟨rfl,hx,_⟩
  · have he : p.a Z = p.a X := fixed_inherit hx hz hc card_I
    have hb : D+2 ≤ (p.a Y ∪ p.b Z).card := by
      unfold a b
      rw [card_union_of_disjoint (p.cross hd.symm (show Disjoint I J from disjoint_compl_right))]
      exact p.cross_lower hh.2.2.2.1 hc card_I
    refine hb.trans (card_le_card ?_)
    intro i hi
    simp only [recSet,he,Label.supp,diff,mem_union,mem_sdiff] at *
    tauto
  · have he : p.b Z = p.b X := fixed_inherit hx hz hc card_J
    have hb : D+2 ≤ (p.a Z ∪ p.b Y).card := by
      unfold a b
      rw [card_union_of_disjoint (p.cross hd (show Disjoint I J from disjoint_compl_right))]
      exact p.cross_lower hc hh.2.2.2.1 card_I
    refine hb.trans (card_le_card ?_)
    intro i hi
    simp only [recSet,he,Label.supp,diff,mem_union,mem_sdiff] at *
    tauto

theorem IsDiff.right (h : p.IsDiff X Y j) (hh : p.High X Y) (hz : Z ⊆ Y) (hc : 3 ≤ Z.card) :
    D+2 ≤ (p.recSet Z ∪ j.supp).card := by
  simpa using h.swap.left hh.swap hz hc

private theorem partition_diff {A B C E : Finset (Fin t)}
    (ha : Disjoint A E) (hb : Disjoint C B) (he : A ∪ E = C ∪ B) :
    A \ C = B \ E := by
  ext i
  have hh := Finset.ext_iff.mp he i
  have h1 : i ∈ A → i ∉ E := fun h => disjoint_left.mp ha h
  have h2 : i ∈ C → i ∉ B := fun h => disjoint_left.mp hb h
  simp only [mem_union,mem_sdiff] at hh ⊢
  tauto

theorem diff_partition (hh : p.High X Y) (hx : p.flat X) (hy : p.flat Y)
    (hn : ¬ p.same X Y) (hu : (p.recSet X ∪ p.recSet Y).card ≤ D+2) :
    p.a X ≠ p.a Y ∧ p.b X ≠ p.b Y ∧
      diff (p.a X) (p.a Y) = diff (p.b X) (p.b Y) ∧
      ¬Disjoint (p.a X) (p.b X) ∧ ¬Disjoint (p.a Y) (p.b Y) := by
  have hl : Disjoint (p.a X) (p.b Y) := p.cross hh.1 disjoint_compl_right
  have hr : Disjoint (p.a Y) (p.b X) := p.cross hh.1.symm disjoint_compl_right
  have hL : p.a X ∪ p.b Y = p.recSet X ∪ p.recSet Y := by
    apply eq_of_subset_of_card_le (union_subset_union subset_union_left subset_union_right)
    rw [card_union_of_disjoint hl]
    exact hu.trans (p.cross_lower hh.2.1 hh.2.2.2.1 card_I)
  have hR : p.a Y ∪ p.b X = p.recSet X ∪ p.recSet Y := by
    refine eq_of_subset_of_card_le ?_ ?_
    · rw [union_comm (p.a Y)]
      exact union_subset_union subset_union_right subset_union_left
    rw [card_union_of_disjoint hr]
    exact hu.trans (p.cross_lower hh.2.2.2.1 hh.2.1 card_I)
  have he := hL.trans hR.symm
  have h1 := partition_diff hl hr he
  have h2 := partition_diff hr hl he.symm
  have hne : p.a X ≠ p.a Y := by
    intro e
    apply hn
    refine ⟨e,?_⟩
    rw [e,sdiff_self] at h1
    have hs : p.b X ⊆ p.b Y := sdiff_eq_empty_iff_subset.mp h1.symm
    exact eq_of_subset_of_card_le hs ((show (p.b Y).card = (p.b X).card from
      Eq.trans hy.2 (Eq.symm hx.2)).le)
  have hn' : p.b X ≠ p.b Y := by
    intro e
    rw [e,sdiff_self] at h1
    have hs : p.a X ⊆ p.a Y := sdiff_eq_empty_iff_subset.mp h1
    exact hne (eq_of_subset_of_card_le hs ((show (p.a Y).card = (p.a X).card from
      Eq.trans hy.1 (Eq.symm hx.1)).le))
  refine ⟨hne,hn',by simp only [diff,h1,h2],?_,?_⟩
  · intro hd
    apply hne
    refine eq_of_subset_of_card_le ?_ (Eq.trans hy.1 (Eq.symm hx.1)).le
    intro i hi
    by_contra hn
    have h : i ∈ p.b X \ p.b Y := h1 ▸ (show i ∈ p.a X \ p.a Y from mem_sdiff.mpr ⟨hi,hn⟩)
    exact disjoint_left.mp hd hi (mem_sdiff.mp h).1
  · intro hd
    apply hne.symm
    refine eq_of_subset_of_card_le ?_ (Eq.trans hx.1 (Eq.symm hy.1)).le
    intro i hi
    by_contra hn
    have h : i ∈ p.b Y \ p.b X := h2 ▸ (show i ∈ p.a Y \ p.a X from mem_sdiff.mpr ⟨hi,hn⟩)
    exact disjoint_left.mp hd hi (mem_sdiff.mp h).1

end K5.Pattern4
