import K5.TightBase

/-! A mixed vertex loses at most its weight on the distinguished five-set.
Overlapping singleton completions supply the strict extra forbidden color. -/

namespace K5.Tight

open Finset

variable {n t : ℕ} {P X Y H : Finset (Fin n)} {w : Fin n → ℕ}
  {C : PaletteAssignment n t} {L : Finset (Fin t)} {A B : Vertex n}

/-- Singleton completions on one side share a color. Otherwise, adjoining
an opposite completion on the remaining three points overfills the block. -/
theorem Exact.shared (b : Exact P X Y w C L) {i j : Fin n}
    (hi : i ∈ P) (hj : j ∈ P) (hne : i ≠ j) (ha : Fits X {i} A) (hb : Fits X {j} B) :
    ∃ c ∈ C A, c ∈ C B := by
  let I : Finset (Fin n) := {i,j}
  have hs : I ⊆ P := insert_subset hi (singleton_subset_iff.mpr hj)
  have he : I.card = 2 := card_pair hne
  have hk : (P \ I).card = 3 := by rw [card_sdiff_of_subset hs,b.cp,he]
  obtain ⟨D,hd⟩ := complete (show P \ I ⊆ P from sdiff_subset) (by omega)
    b.py (by rw [hk,b.cy];decide)
  have common {k : Fin n} {V : Vertex n} (h : k ∈ I) (hv : Fits X {k} V) :
      C V ⊆ L ∧ Disjoint (C V) (C D) := by
    have h1 : ({k} : Finset (Fin n)) ⊆ I := singleton_subset_iff.mpr h
    have h2 := h1.trans hs
    exact ⟨b.left V (hv.2.trans (union_subset_union h2 Subset.rfl)),
      b.col.2 (b.sides h2 sdiff_subset (sd_disj.mono_left h1) hv hd)⟩
  obtain ⟨sa,da⟩ := common (show i ∈ I by simp [I]) ha
  obtain ⟨sb,db⟩ := common (show j ∈ I by simp [I]) hb
  have sd := b.right D (hd.2.trans (union_subset_union sdiff_subset Subset.rfl))
  by_contra! hn
  have hc := card_le_card (union_subset (union_subset sa sb) sd)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨da,db⟩),
    card_union_of_disjoint (disjoint_left.mpr hn),b.tight] at hc
  have wi := b.weight ha
  have wj := b.weight hb
  have wd := b.swap.weight hd
  have sw : (P \ I).sum w + I.sum w = P.sum w := sum_sdiff hs
  have ew : I.sum w = ({i} : Finset (Fin n)).sum w + ({j} : Finset (Fin n)).sum w := by
    simp [I,hne]
  omega

/-- A vertex outside a nine-point ground leaves enough side points to
complete its complementary part of P while avoiding the vertex. -/
theorem Exact.avoid (b : Exact P X Y w C L) (h : H = A.val ∩ P)
    (hn : ¬ A.val ⊆ P ∪ X) : ∃ D, Fits X (P \ H) D ∧ KneserAdj A D := by
  subst H
  have hc : ((A.val ∩ P) ∪ (A.val ∩ X)).card < 5 := by
    refine lt_of_lt_of_eq (card_lt_card ?_) A.property
    refine ⟨union_subset inter_subset_left inter_subset_left,fun he => hn (he.trans ?_)⟩
    exact union_subset_union inter_subset_right inter_subset_right
  have hd : Disjoint (A.val ∩ P) (A.val ∩ X) :=
    b.px.mono inter_subset_right inter_subset_right
  rw [card_union_of_disjoint hd] at hc
  have hw := card_inter_add_card_sdiff X A.val
  rw [inter_comm,b.cx] at hw
  have hr : P \ (A.val ∩ P) ⊆ P := sdiff_subset
  have hr' := card_sdiff_of_subset (show A.val ∩ P ⊆ P from inter_subset_right)
  rw [b.cp] at hr'
  obtain ⟨D,hD⟩ := complete hr (by omega) (b.px.mono_right
    (show X \ A.val ⊆ X from sdiff_subset)) (by omega)
  refine ⟨D,⟨hD.1,hD.2.trans (union_subset_union Subset.rfl sdiff_subset)⟩,?_⟩
  refine (disjoint_union_right.mpr ⟨?_,sd_disj⟩).mono_right hD.2
  exact disjoint_left.mpr fun i hi hi' =>
    (mem_sdiff.mp hi').2 (mem_inter.mpr ⟨hi,(mem_sdiff.mp hi').1⟩)

theorem Exact.mixed (b : Exact P X Y w C L) (hx : ¬ A.val ⊆ P ∪ X)
    (hy : ¬ A.val ⊆ P ∪ Y) (hp : (A.val ∩ P).Nonempty) :
    (C A ∩ L).card ≤ (A.val ∩ P).sum w := by
  let H := A.val ∩ P
  have hs : H ⊆ P := inter_subset_right
  have hh : H.card ≤ 5 := (card_le_card hs).trans b.cp.le
  obtain ⟨i,hi⟩ := hp
  have hr : (P \ H).Nonempty := by
    obtain ⟨j,hj,hj'⟩ := not_subset.mp (show ¬P ⊆ A.val by
      intro h
      exact hx ((eq_of_subset_of_card_le h (by rw [A.property,b.cp])).ge.trans subset_union_left))
    exact ⟨j,mem_sdiff.mpr ⟨hj,fun he => hj' (mem_inter.mp he).1⟩⟩
  obtain ⟨j,hj⟩ := hr
  obtain ⟨hjp,hj'⟩ := mem_sdiff.mp hj
  have hip := hs hi
  have hne : i ≠ j := fun e => hj' (e ▸ hi)
  obtain ⟨U,_,hu,_,_⟩ := b.single hip
  obtain ⟨V,_,hv,_,_⟩ := b.single hjp
  obtain ⟨c,hcu,hcv⟩ := b.shared hip hjp hne hu hv
  obtain ⟨D,hd,had⟩ := b.avoid (show H = A.val ∩ P from rfl) hx
  obtain ⟨E,he,hae⟩ := b.swap.avoid (show H = A.val ∩ P from rfl) hy
  obtain ⟨Q,hq⟩ := complete hs hh b.py (by
    rw [b.cy]
    have ht : 0 < H.card := card_pos.mpr ⟨i,hi⟩
    omega)
  have hcl := b.left U (hu.2.trans
    (union_subset_union (singleton_subset_iff.mpr hip) Subset.rfl)) hcu
  have hcE : c ∉ C E := disjoint_left.mp (b.col.2 (b.sides (singleton_subset_iff.mpr hip)
    sdiff_subset (sd_disj.mono_left (singleton_subset_iff.mpr hi)) hu he)) hcu
  have hcQ : c ∉ C Q := disjoint_left.mp (b.col.2 (b.sides (singleton_subset_iff.mpr hjp)
    hs (sd_disj.symm.mono_left (singleton_subset_iff.mpr hj)) hv hq)) hcv
  have hcD : c ∈ C D := by
    rw [← b.swap.partition hs hq hd] at hcl
    exact (mem_union.mp hcl).resolve_left hcQ
  have hca : c ∉ C A := disjoint_left.mp (b.col.2 had).symm hcD
  have hsub : insert c (C E) ⊆ L := insert_subset hcl
    (b.right E (he.2.trans (union_subset_union sdiff_subset Subset.rfl)))
  have hdj : Disjoint (insert c (C E)) (C A ∩ L) :=
    disjoint_insert_left.mpr ⟨fun h => hca (mem_inter.mp h).1,
      (b.col.2 hae).symm.mono_right inter_subset_left⟩
  have hl := card_le_card (union_subset hsub (show C A ∩ L ⊆ L from inter_subset_right))
  rw [card_union_of_disjoint hdj,card_insert_of_notMem hcE,b.tight] at hl
  have hw := b.swap.weight he
  have ht : (P \ H).sum w + H.sum w = P.sum w := sum_sdiff hs
  change (C A ∩ L).card ≤ H.sum w
  omega

end K5.Tight

