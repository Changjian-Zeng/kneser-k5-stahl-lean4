import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Data.Finset.Max

/-! The sum bound for two nonempty cross-intersecting families.
Choose a maximizing pair and minimize the size of its first family.
A translate of the first family that meets it must equal it. -/

namespace K5.HM

open Finset

variable {α : Type*} [DecidableEq α] {U : Finset α} {r : ℕ}
  {F G : Finset (Finset α)} {i j : α}

def Cross (F G : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ G, ¬ Disjoint A B

def tw (i j : α) (A : Finset α) := A.map (Equiv.swap i j).toEmbedding

theorem mem_tw {A : Finset α} {x : α} : x ∈ tw i j A ↔ Equiv.swap i j x ∈ A := by
  rw [tw, mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    change Equiv.swap i j (Equiv.swap i j a) ∈ A
    simpa using ha
  · intro h
    exact ⟨Equiv.swap i j x, h, by change Equiv.swap i j (Equiv.swap i j x) = x; simp⟩

theorem tw_involutive (A : Finset α) : tw i j (tw i j A) = A := by
  ext x
  simp [mem_tw]

theorem tw_same {A : Finset α} (h : i ∈ A ↔ j ∈ A) : tw i j A = A := by
  ext x
  rw [mem_tw]
  by_cases hxi : x = i
  · rw [hxi, Equiv.swap_apply_left]; exact h.symm
  by_cases hxj : x = j
  · rw [hxj, Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

theorem tw_sub {A : Finset α} (hi : i ∈ U) (hj : j ∈ U) (hA : A ∈ U.powersetCard r) :
    tw i j A ∈ U.powersetCard r := by
  obtain ⟨hAu, hAc⟩ := mem_powersetCard.mp hA
  refine mem_powersetCard.mpr ⟨?_, by rw [tw, card_map, hAc]⟩
  intro x hx
  have hu := hAu (mem_tw.mp hx)
  by_cases hxi : x = i
  · exact hxi.symm ▸ hi
  by_cases hxj : x = j
  · exact hxj.symm ▸ hj
  rwa [Equiv.swap_apply_of_ne_of_ne hxi hxj] at hu

def Pair (U : Finset α) (r : ℕ) (F G : Finset (Finset α)) : Prop :=
  F ⊆ U.powersetCard r ∧ G ⊆ U.powersetCard r ∧ F.Nonempty ∧ G.Nonempty ∧ Cross F G

def Extremal (U : Finset α) (r : ℕ) (F G : Finset (Finset α)) : Prop :=
  Pair U r F G ∧ ∀ A B, Pair U r A B →
    A.card + B.card ≤ F.card + G.card ∧ (F.card + G.card = A.card + B.card → F.card ≤ A.card)

omit [DecidableEq α] in
private theorem extremal_exists (h : Pair U r F G) :
    ∃ A B, Extremal U r A B ∧ F.card + G.card ≤ A.card + B.card := by
  classical
  let fs := (U.powersetCard r).powerset
  let ps := (fs ×ˢ fs).filter fun p => Pair U r p.1 p.2
  have hm : ∀ {A B}, (A,B) ∈ ps ↔ Pair U r A B := by
    intro A B
    simp only [ps, fs, mem_filter, mem_product, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1,h.2.1⟩,h⟩⟩
  let size : Finset (Finset α) × Finset (Finset α) → ℕ := fun p => p.1.card + p.2.card
  obtain ⟨p, hp, hmax⟩ := exists_max_image ps size ⟨(F,G),hm.mpr h⟩
  let best := ps.filter (fun q => size q = size p)
  have hb : p ∈ best := mem_filter.mpr ⟨hp,rfl⟩
  obtain ⟨⟨A,B⟩, hab, hmin⟩ := exists_min_image best (fun q => q.1.card) ⟨p,hb⟩
  obtain ⟨hs,hq⟩ := mem_filter.mp hab
  have hm' : ∀ X Y, Pair U r X Y → X.card + Y.card ≤ A.card + B.card := by
    intro X Y hx
    change size (X,Y) ≤ size (A,B)
    rw [hq]
    exact hmax _ (hm.mpr hx)
  refine ⟨A,B,⟨hm.mp hs, fun X Y hx => ⟨hm' X Y hx, fun he => ?_⟩⟩,hm' F G h⟩
  exact hmin (X,Y) (mem_filter.mpr ⟨hm.mpr hx,he.symm.trans hq⟩)

private theorem extremal_block (he : Extremal U r F G)
    {A B : Finset (Finset α)} (hp : Pair U r A B)
    (ha : A.card = F.card) (hb : B.card = G.card) (h : (F ∩ A).Nonempty) :
    A = F := by
  obtain ⟨hf,hg,hfn,hgn,hc⟩ := he.1
  obtain ⟨has,hbs,_,_,hab⟩ := hp
  have hfg : F.card ≤ G.card := by
    apply (he.2 G F ⟨hg,hf,hgn,hfn,fun X hx Y hy hd => hc Y hy X hx hd.symm⟩).2
    omega
  have h1 : Pair U r (F ∩ A) (G ∪ B) := by
    refine ⟨(inter_subset_left.trans hf),union_subset hg hbs,h,hgn.mono subset_union_left,?_⟩
    intro X hx Y hy
    rcases mem_union.mp hy with hy | hy
    · exact hc X (mem_inter.mp hx).1 Y hy
    · exact hab X (mem_inter.mp hx).2 Y hy
  obtain ⟨u,v⟩ := he.2 _ _ h1
  have a := card_union_add_card_inter F A
  have b := card_union_add_card_inter G B
  have h2 : Pair U r (F ∪ A) (G ∩ B) := by
    refine ⟨union_subset hf has,inter_subset_left.trans hg,hfn.mono subset_union_left,
      card_pos.mp (by have := card_pos.mpr h; omega),?_⟩
    intro X hx Y hy
    rcases mem_union.mp hx with hx | hx
    · exact hc X hx Y (mem_inter.mp hy).1
    · exact hab X hx Y (mem_inter.mp hy).2
  have w := (he.2 _ _ h2).1
  have e := v (by omega)
  have e' : F ∩ A = F := eq_of_subset_of_card_le inter_subset_left e
  have e'' : F ∩ A = A := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact e''.symm.trans e'

private theorem fixed_swap (he : Extremal U r F G) (hi : i ∈ U) (hj : j ∈ U)
    {A : Finset α} (hA : A ∈ F) (heq : i ∈ A ↔ j ∈ A) :
    ∀ X ∈ F, tw i j X ∈ F := by
  let f := tw i j
  have hinj : Function.Injective f := Function.LeftInverse.injective
    (show Function.LeftInverse f f from fun X => tw_involutive X)
  obtain ⟨hf,hg,hfn,hgn,hc⟩ := he.1
  have hp : Pair U r (F.image f) (G.image f) := by
    refine ⟨?_,?_,hfn.image f,hgn.image f,?_⟩
    · intro X hx
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      exact tw_sub hi hj (hf hx')
    · intro X hx
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      exact tw_sub hi hj (hg hx')
    · intro X hx Y hy hd
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
      exact hc x hx' y hy' ((disjoint_map _).mp hd)
  have ha : (F ∩ F.image f).Nonempty :=
    ⟨A,mem_inter.mpr ⟨hA,mem_image.mpr ⟨A,hA,tw_same heq⟩⟩⟩
  have eq := extremal_block he hp (card_image_of_injective _ hinj) (card_image_of_injective _ hinj) ha
  intro X hx
  rw [← eq]
  exact mem_image.mpr ⟨X,hx,rfl⟩

/-- Two distinct members force closure under every one-point replacement. -/
private theorem free_swap (he : Extremal U r F G) (hn : 2*r < U.card)
    {X Y : Finset α} (hx : X ∈ F) (hy : Y ∈ F) (hne : X ≠ Y)
    (hi : i ∈ X) (hj : j ∉ X) (hju : j ∈ U) : tw i j X ∈ F := by
  obtain ⟨hxu,hxc⟩ := mem_powersetCard.mp (he.1.1 hx)
  have hyc := (mem_powersetCard.mp (he.1.1 hy)).2
  obtain ⟨p,hpx,hpy⟩ := not_subset.mp
    (show ¬ X ⊆ Y from fun hs => hne (eq_of_subset_of_card_le hs (by omega)))
  let Z := tw i p Y
  have hz : Z ∈ F := fixed_swap he (hxu hi) (hxu hpx) hx (iff_of_true hi hpx) Y hy
  have hiz : i ∉ Z := by simp [Z,mem_tw,hpy]
  have hzc := (mem_powersetCard.mp (he.1.1 hz)).2
  obtain ⟨q,hqu,hq⟩ := exists_mem_notMem_of_card_lt_card
    (show (X ∪ Z).card < U.card from (card_union_le X Z).trans_lt (by omega))
  have hqx : q ∉ X := fun h => hq (mem_union_left _ h)
  have hqz : q ∉ Z := fun h => hq (mem_union_right _ h)
  have hw := fixed_swap he hju hqu hx (iff_of_false hj hqx) Z hz
  have hiw : i ∉ tw j q Z := by
    rw [mem_tw, Equiv.swap_apply_of_ne_of_ne (show i ≠ j from fun e => hj (e ▸ hi))
      (show i ≠ q from fun e => hqx (e ▸ hi))]
    exact hiz
  have hjw : j ∉ tw j q Z := by simp [mem_tw,hqz]
  exact fixed_swap he (hxu hi) hju hw (iff_of_false hiw hjw) X hx

private theorem singleton (he : Extremal U r F G) (hn : 2*r < U.card) :
    F.card = 1 := by
  obtain ⟨hf,hg,hfn,hgn,hc⟩ := he.1
  obtain ⟨B,hb⟩ := hgn
  obtain ⟨X,hx,hmin⟩ := exists_min_image F (fun X => (X ∩ B).card) hfn
  by_contra hne
  obtain ⟨Y,hy,hxy⟩ : ∃ Y ∈ F, X ≠ Y := by
    by_contra! ho
    exact hne (card_eq_one.mpr ⟨X, ext fun Y => ⟨fun hy => mem_singleton.mpr
      (ho Y hy).symm, fun hy => (mem_singleton.mp hy).symm ▸ hx⟩⟩)
  obtain ⟨i,hix,hib⟩ := not_disjoint_iff.mp (hc X hx B hb)
  have hxc := (mem_powersetCard.mp (hf hx)).2
  have hbc := (mem_powersetCard.mp (hg hb)).2
  obtain ⟨j,hju,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show (X ∪ B).card < U.card from (card_union_le X B).trans_lt (by omega))
  have hjx : j ∉ X := fun h => hj (mem_union_left _ h)
  have hjb : j ∉ B := fun h => hj (mem_union_right _ h)
  have hm := hmin _ (free_swap he hn hx hy hxy hix hjx hju)
  have sub : tw i j X ∩ B ⊆ (X ∩ B).erase i := by
    intro x hx'
    obtain ⟨hxt,hxb⟩ := mem_inter.mp hx'
    have hxi : x ≠ i := by rintro rfl; simp [mem_tw,hjx] at hxt
    have hxj : x ≠ j := fun e => hjb (e ▸ hxb)
    rw [mem_tw, Equiv.swap_apply_of_ne_of_ne hxi hxj] at hxt
    exact mem_erase.mpr ⟨hxi, mem_inter.mpr ⟨hxt,hxb⟩⟩
  exact (not_lt.mpr (hm.trans (card_le_card sub))) (card_erase_lt_of_mem (mem_inter.mpr ⟨hix,hib⟩))

theorem cross_bound (hn : 2*r < U.card) (h : Pair U r F G) :
    F.card + G.card + (U.card-r).choose r ≤ U.card.choose r + 1 := by
  obtain ⟨A,B,he,hl⟩ := extremal_exists h
  have h1 := singleton he hn
  obtain ⟨X,hx⟩ := he.1.2.2.1
  obtain ⟨hxu,hxc⟩ := mem_powersetCard.mp (he.1.1 hx)
  have hd : Disjoint B ((U \ X).powersetCard r) := by
    refine disjoint_left.mpr fun Y hy hY => he.1.2.2.2.2 X hx Y hy ?_
    exact disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp ((mem_powersetCard.mp hY).1 hi')).2 hi
  have hb : (U \ X).powersetCard r ⊆ U.powersetCard r := by
    intro Y hY
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hY
    exact mem_powersetCard.mpr ⟨hs.trans sdiff_subset, hc⟩
  have hh := card_le_card (union_subset he.1.2.1 hb)
  rw [card_union_of_disjoint hd,card_powersetCard,card_powersetCard,
    card_sdiff_of_subset hxu,hxc] at hh
  omega

end K5.HM
