import K5.Levels

/-!
# The first five levels of a chain

A flat four-set and each of its three-faces carry the same two-column
record. Counting that extension as a repeated level gives at most five
distinct labels in the low part of a chain. A rank comparison orients
the labels, using the two actual sides only for a tie of small ranks.
-/

namespace K5.Pattern4
open Finset
open scoped Classical
noncomputable section

variable {m t D : ℕ} (p : Pattern4 m t D)

def Low (z : Pair m) : Prop :=
  (z.1.card ≤ 2 ∨ z.2.card ≤ 2) ∧
    (degree z ≤ 5 ∨ (z.1.card = 4 ∧ p.flat z.1) ∨ (z.2.card = 4 ∧ p.flat z.2))

def sideLevel (X : Finset (Fin m)) : ℕ :=
  if X.card = 4 ∧ p.flat X then 3 else X.card

def lv (z : Pair m) : ℕ := p.sideLevel z.1 + p.sideLevel z.2

def lowPart (X : Finset (Fin m)) : Finset (Fin t) :=
  if p.sideLevel X = 3 then p.recSet X else p.S X

def lowSign (z : Pair m) : Bool :=
  if p.sideLevel z.1 = p.sideLevel z.2 then orient z.1 z.2
  else decide (p.sideLevel z.1 > p.sideLevel z.2)

def lowLabel (z : Pair m) : Label t :=
  ⟨⟨p.lv z % 16, Nat.mod_lt _ (by decide)⟩, p.lowPart z.1, p.lowPart z.2, p.lowSign z⟩

variable {z y : Pair m} {X Y : Finset (Fin m)}

theorem low_swap (z : Pair m) : p.Low z.swap ↔ p.Low z := by
  simp only [Low,degree,Prod.fst_swap,Prod.snd_swap,Nat.add_comm z.2.card z.1.card]
  tauto

theorem not_low (hs : Small z) (h : ¬ p.Low z) :
    (3 ≤ z.1.card ∧ 3 ≤ z.2.card) ∨
    (z.1.card = 4 ∧ z.2.card = 2 ∧ ¬p.flat z.1) ∨
    (z.1.card = 2 ∧ z.2.card = 4 ∧ ¬p.flat z.2) := by
  have ha := hs.2.2.1
  have hb := hs.2.2.2
  unfold Low degree at h
  by_cases hx : z.1.card ≤ 2
  · have he := fun ht => h ⟨Or.inl hx,ht⟩
    have hu : ¬ z.1.card + z.2.card ≤ 5 := fun h' => he (Or.inl h')
    exact Or.inr (Or.inr ⟨by omega,by omega,fun hf => he (Or.inr (Or.inr ⟨by omega,hf⟩))⟩)
  by_cases hy : z.2.card ≤ 2
  · have he := fun ht => h ⟨Or.inr hy,ht⟩
    have hu : ¬ z.1.card + z.2.card ≤ 5 := fun h' => he (Or.inl h')
    exact Or.inr (Or.inl ⟨by omega,by omega,fun hf => he (Or.inr (Or.inl ⟨by omega,hf⟩))⟩)
  exact Or.inl ⟨by omega,by omega⟩

private theorem side_bounds (X : Finset (Fin m)) :
    p.sideLevel X ≤ X.card ∧
    (p.sideLevel X = X.card ∨ (p.sideLevel X = 3 ∧ X.card = 4 ∧ p.flat X)) := by
  unfold sideLevel
  split
  · rename_i h
    exact ⟨by omega,Or.inr ⟨rfl,h⟩⟩
  · exact ⟨le_rfl,Or.inl rfl⟩

private theorem low_lv (hs : Small z) (hl : p.Low z) :
    1 ≤ p.lv z ∧ p.lv z ≤ 5 := by
  have ha := p.side_bounds z.1
  have hb := p.side_bounds z.2
  have hc := card_pos.mpr hs.2.1
  rw [card_union_of_disjoint hs.1] at hc
  unfold lv
  refine ⟨by omega,?_⟩
  obtain ⟨h,h'⟩ := hl
  rcases h' with hh | h1 | h2
  · unfold degree at hh
    omega
  · have he : p.sideLevel z.1 = 3 := ite_eq_left h1
    omega
  · have he : p.sideLevel z.2 = 3 := ite_eq_left h2
    omega

theorem low_kind (hs : Small z) (hl : p.Low z) :
    (p.lowLabel z).kind.val = p.lv z ∧ 1 ≤ p.lv z ∧ p.lv z ≤ 5 := by
  have h := p.low_lv hs hl
  exact ⟨Nat.mod_eq_of_lt (by omega : p.lv z < 16),h⟩

theorem low_odd (hs : Small z) (_hl : p.Low z) : p.lowLabel z.swap = (p.lowLabel z).rev := by
  have hne : z.1 ≠ z.2 := fun e => hs.ne_swap (Prod.ext e.symm e)
  have hsg : p.lowSign z.swap = !(p.lowSign z) := by
    simp only [lowSign,Prod.fst_swap,Prod.snd_swap]
    by_cases he : p.sideLevel z.1 = p.sideLevel z.2
    · rw [ite_eq_left he.symm, ite_eq_left he, orient_rev hne]
    · rw [ite_eq_right (Ne.symm he),ite_eq_right he]
      rcases lt_or_gt_of_ne he with h|h <;> simp [h,not_lt_of_ge h.le]
  have he : p.lv z.swap = p.lv z := Nat.add_comm _ _
  simp only [lowLabel,Label.rev,he,hsg,Prod.fst_swap,Prod.snd_swap]

private theorem lowPart_sub (X : Finset (Fin m)) : p.lowPart X ⊆ p.S X := by
  unfold lowPart
  split
  · exact p.rec_sub _
  · exact Subset.rfl

theorem low_sub (_hs : Small z) (_hl : p.Low z) :
    (p.lowLabel z).left ⊆ p.S z.1 ∧ (p.lowLabel z).right ⊆ p.S z.2 :=
  ⟨p.lowPart_sub _,p.lowPart_sub _⟩

private theorem lowPart_rec (X : Finset (Fin m)) : p.recSet X ⊆ p.lowPart X := by
  unfold lowPart
  split
  · exact Subset.rfl
  · exact p.rec_sub _

private theorem lowPart_nonempty (hX : 1 ≤ X.card) : (p.lowPart X).Nonempty := by
  by_cases h : p.sideLevel X = 3
  · have hx := (p.side_bounds X).1
    have hq := p.qmin (X:=X) (I:=I) (by rw [card_I]; omega)
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (p.Q X I).card by omega)
    exact ⟨c,p.lowPart_rec X (mem_union_left _ hc)⟩
  · rw [lowPart,ite_eq_right h]
    exact card_pos.mp ((Nat.succ_pos _).trans_le (p.one hX))

theorem low_nonempty (hs : Small z) (_hl : p.Low z) : (p.lowLabel z).supp.Nonempty := by
  have hc := card_pos.mpr hs.2.1
  rw [card_union_of_disjoint hs.1] at hc
  by_cases h : 1 ≤ z.1.card
  · exact (p.lowPart_nonempty h).mono subset_union_left
  · exact (p.lowPart_nonempty (show 1 ≤ z.2.card by omega)).mono subset_union_right

private theorem part_size (hX : 1 ≤ X.card) (hr : p.sideLevel X ≠ 3) :
    D + 1 ≤ (p.lowPart X).card := by
  rw [lowPart,ite_eq_right hr]
  exact p.one hX

theorem low_size (hs : Small z) (hl : p.Low z) (hr : p.lv z ≠ 3) :
    D+1 ≤ (p.lowLabel z).supp.card := by
  have hc := card_pos.mpr hs.2.1
  rw [card_union_of_disjoint hs.1] at hc
  have ha := p.side_bounds z.1
  have hb := p.side_bounds z.2
  have ht := hl.1
  unfold lv at hr
  by_cases h : 1 ≤ z.1.card ∧ p.sideLevel z.1 ≠ 3
  · exact (p.part_size h.1 h.2).trans (card_le_card subset_union_left)
  · have hy : 1 ≤ z.2.card ∧ p.sideLevel z.2 ≠ 3 := by omega
    exact (p.part_size hy.1 hy.2).trans (card_le_card subset_union_right)

theorem low_rec (hs : Small z) (_hl : p.Low z)
    (hr : (p.lowLabel z).supp.card < D+1 ∨ p.lv z = 5) :
    (3 ≤ z.1.card ∧ p.recSet z.1 ⊆ (p.lowLabel z).supp) ∨
    (3 ≤ z.2.card ∧ p.recSet z.2 ⊆ (p.lowLabel z).supp) := by
  by_cases hx : 3 ≤ z.1.card
  · exact Or.inl ⟨hx,(p.lowPart_rec _).trans subset_union_left⟩
  by_cases hy : 3 ≤ z.2.card
  · exact Or.inr ⟨hy,(p.lowPart_rec _).trans subset_union_right⟩
  have hc := card_pos.mpr hs.2.1
  rw [card_union_of_disjoint hs.1] at hc
  have ha := (p.side_bounds z.1).1
  have hb := (p.side_bounds z.2).1
  have hl : (p.lowLabel z).supp.card < D+1 :=
    hr.resolve_right (by unfold lv; omega)
  by_cases h : 1 ≤ z.1.card
  · exact (not_le.mpr hl ((p.part_size h (by omega)).trans (card_le_card subset_union_left))).elim
  · exact (not_le.mpr hl ((p.part_size (show 1 ≤ z.2.card by omega) (by omega)).trans
      (card_le_card subset_union_right))).elim

private theorem side_mono (h : X ⊆ Y) : p.sideLevel X ≤ p.sideLevel Y := by
  by_cases he : X = Y
  · rw [he]
  have hc : X.card < Y.card := lt_of_not_ge fun hn => he (eq_of_subset_of_card_le h hn)
  have hx := p.side_bounds X
  have hy := p.side_bounds Y
  omega

private theorem side_same (h : X ⊆ Y) (he : p.sideLevel X = p.sideLevel Y) :
    p.lowPart X = p.lowPart Y ∧ (p.sideLevel X ≠ 3 → X = Y) := by
  by_cases hxy : X = Y
  · exact ⟨by rw [hxy],fun _ => hxy⟩
  have hc : X.card < Y.card := lt_of_not_ge fun hn => hxy (eq_of_subset_of_card_le h hn)
  have hx := (p.side_bounds X).1
  have hy := (p.side_bounds Y).2
  have hflat : p.flat Y := by
    rcases hy with he'|hf
    · omega
    · exact hf.2.2
  have h3 : p.sideLevel X = 3 := by omega
  have ha := p.fixed_face hflat.1 h (by rw [card_I]; omega)
  have hb := p.fixed_face hflat.2 h (by rw [card_J]; omega)
  exact ⟨by simp [lowPart,h3,← he,recSet,a,b,ha,hb],fun hne => (hne h3).elim⟩

private theorem low_same_le (hl : p.Low z) (hc : z ≤ y) (he : p.lv z = p.lv y) :
    p.lowLabel z = p.lowLabel y := by
  have hx := p.side_mono hc.1
  have hy := p.side_mono hc.2
  have he' := he
  unfold lv at he'
  have hx' : p.sideLevel z.1 = p.sideLevel y.1 := by omega
  have hy' : p.sideLevel z.2 = p.sideLevel y.2 := by omega
  obtain ⟨ha,he1⟩ := p.side_same hc.1 hx'
  obtain ⟨hb,he2⟩ := p.side_same hc.2 hy'
  have hsign : p.lowSign z = p.lowSign y := by
    by_cases h : p.sideLevel z.1 = p.sideLevel z.2
    · have ht := hl.1
      have h1 := (p.side_bounds z.1).1
      have h2 := (p.side_bounds z.2).1
      have e : z = y := Prod.ext (he1 (by omega)) (he2 (by omega))
      rw [e]
    · simp [lowSign,← hx',← hy',h]
  simp only [lowLabel,he,ha,hb,hsign]

/-- Equal levels on one chain give the same oriented label. -/
theorem low_same (_hs : Small z) (hl : p.Low z) (_ht : Small y) (hk : p.Low y)
    (hc : z ≤ y ∨ y ≤ z) (he : p.lv z = p.lv y) : p.lowLabel z = p.lowLabel y :=
  hc.elim (fun h => p.low_same_le hl h he) (fun h => (p.low_same_le hk h he.symm).symm)

end

end K5.Pattern4

