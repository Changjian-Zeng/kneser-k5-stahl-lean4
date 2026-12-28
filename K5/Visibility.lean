import K5.Support
import K5.Finite

/-!
# A local form of the weighted conjecture

The local condition controls the number of colours retained after a
suitable deletion of four points. There is no bound on the size of the
colour universe in this condition.
-/

namespace K5

open Finset Stahl
open scoped Classical

noncomputable def positiveSites {n : ℕ} (w : PointWeight n) := univ.filter fun i => w i ≠ 0

variable {m n t j : ℕ}

/-- All colours occurring on vertices contained in a specified set. -/
def visible (P : PaletteAssignment m t) (U : Finset (Fin m)) :=
  (univ.filter fun A : Vertex m => A.val ⊆ U).biUnion P

/-- Local visibility on ground sets with at most `j` positive weights. -/
def Visibility (j : ℕ) : Prop :=
  ∀ {m t : ℕ}, 9 ≤ m → ∀ (w : PointWeight m),
    (positiveSites w).card ≤ j →
    ∀ P : PaletteAssignment m t, Separated P →
    (∀ A, weightedDemand 1 w A ≤ (P A).card) →
    ∃ R : Finset (Fin m), R.card = 4 ∧ m-8 + Rᶜ.sum w ≤ (visible P Rᶜ).card

def SupportFormula (j : ℕ) : Prop :=
  ∀ {n : ℕ}, 10 ≤ n → ∀ (w : PointWeight n),
    (positiveSites w).card ≤ j →
    Exact (weightedDemand 1 w) (n-8 + ∑ i,w i)

namespace Visibility

private theorem inclusion (P : PaletteAssignment m t) {U : Finset (Fin m)}
    (A : Vertex m) (h : A.val ⊆ U) : P A ⊆ visible P U :=
  fun _ hc => mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,h⟩,hc⟩

/-- Choose a point whose removal leaves at most `j` positive weights. -/
private theorem choose_point (w : PointWeight (m+1))
    (hw : (positiveSites w).card ≤ j+1) :
    ∃ p : Fin (m+1), ((positiveSites w).erase p).card ≤ j := by
  rcases (positiveSites w).eq_empty_or_nonempty with h|⟨p,hp⟩
  · exact ⟨0,by simp [h]⟩
  · exact ⟨p,by rw [card_erase_of_mem hp]; omega⟩

private theorem lower (h : Visibility j) (hm : 9 ≤ m) (w : PointWeight (m+1))
    (hw : (positiveSites w).card ≤ j+1)
    (P : PaletteAssignment (m+1) t) (hp : IsWeightedColoring (weightedDemand 1 w) P) :
    m+1-8 + (∑ i,w i) ≤ t := by
  obtain ⟨p,hp'⟩ := choose_point w hw
  let e := p.succAboveEmb
  have hne (S : Finset (Fin m)) : p ∉ S.map e := by
    intro hs
    obtain ⟨i,_,hi⟩ := mem_map.mp hs
    exact Fin.succAbove_ne p i hi
  have hem : univ.map e = univ.erase p := by
    apply eq_of_subset_of_card_le
    · exact subset_erase.mpr ⟨subset_univ _,hne univ⟩
    · simp [card_erase_of_mem]
  let v : PointWeight m := fun i => w (e i)
  have hv : (positiveSites v).card ≤ j := by
    apply le_trans _ hp'
    unfold positiveSites
    rw [← filter_erase,← hem,filter_map,card_map]
    apply le_of_eq
    congr 1
  unfold PointWeight at w v
  let Q : PaletteAssignment m t := fun A => P (liftVertex e A)
  have hsep : Separated Q := fun _ _ ha => hp.2 ((disjoint_map e).mpr ha)
  have hd (A : Vertex m) : weightedDemand 1 v A ≤ (Q A).card := by
    rw [show Q A = P (liftVertex e A) from rfl,hp.1]
    change 1 + A.val.sum v ≤ 1 + (A.val.map e).sum w
    rw [sum_map]
  obtain ⟨R,hr,hV⟩ := h hm v hv Q hsep hd
  let B : Vertex (m+1) := ⟨insert p (R.map e),by rw [card_insert_of_notMem (hne R),card_map,hr]⟩
  have hb : (P B).card = 1 + (w p + R.sum v) := by
    rw [hp.1]
    change 1 + (insert p (R.map e)).sum w = _
    rw [sum_insert (hne R),sum_map]
  have hs : Disjoint (P B) (visible Q Rᶜ) := by
    apply disjoint_left.mpr
    intro c hc hc'
    obtain ⟨A,ha,ha'⟩ := mem_biUnion.mp hc'
    have hab : Disjoint A.val R := subset_compl_iff_disjoint_right.mp (mem_filter.mp ha).2
    have hadj : KneserAdj B (liftVertex e A) :=
      disjoint_insert_left.mpr ⟨hne _,(disjoint_map e).mpr hab.symm⟩
    exact disjoint_left.mp (hp.2 hadj) hc ha'
  have htotal := card_le_univ (P B ∪ visible Q Rᶜ)
  rw [card_union_of_disjoint hs,Fintype.card_fin,hb] at htotal
  have hs1 : (∑ i,v i) + w p = ∑ i,w i := by
    have ht := sum_erase_add univ w (mem_univ p)
    rw [← hem,sum_map] at ht
    exact ht
  have hs2 : R.sum v + Rᶜ.sum v = ∑ i,v i := sum_add_sum_compl R v
  omega

theorem formula (h : Visibility j) : SupportFormula (j+1) := by
  intro n hn w hw
  have htop := upper hn w 0 1 (by decide)
  rw [show 5*0+1 = 1 by decide,show target w 0 1 = n-8 + ∑ i,w i by
    simp only [target,Nat.mul_zero]; omega] at htop
  refine ⟨htop,?_⟩
  intro t P hp
  cases n with
  | zero => omega
  | succ m => exact lower h (by omega) w hw P hp

end Visibility

namespace Visibility

private def old (A : Vertex (m+1)) : Finset (Fin m) :=
  univ.filter fun i => i.succ ∈ A.val

private theorem old_map (A : Vertex (m+1)) :
    (old A).map (Fin.succEmb m) = A.val.erase 0 := by
  ext i
  cases i using Fin.cases with
  | zero => simp [Finset.mem_map,Fin.succEmb]
  | succ i => simp [Fin.succEmb,old]

private theorem old_five (A : Vertex (m+1)) (ha : 0 ∉ A.val) : (old A).card = 5 := by
  rw [← card_map (Fin.succEmb m),old_map,erase_eq_of_notMem ha,A.property]

private theorem old_four (A : Vertex (m+1)) (ha : 0 ∈ A.val) : (old A).card = 4 := by
  rw [← card_map (Fin.succEmb m),old_map,card_erase_of_mem ha,A.property]

private theorem old_adj {A B : Vertex (m+1)} (hab : KneserAdj A B) :
    Disjoint (old A) (old B) := by
  apply disjoint_left.mpr
  intro i ha hb
  exact disjoint_left.mp hab (mem_filter.mp ha).2 (mem_filter.mp hb).2

private def added (w : PointWeight m) (k : ℕ) : PointWeight (m+1) := Fin.cons k w

private theorem added_sum (w : PointWeight m) (k : ℕ) :
    (∑ i, added w k i) = k + ∑ i,w i := by
  exact Fin.sum_univ_succ (added w k)

private theorem added_support (w : PointWeight m) (k : ℕ) :
    (positiveSites (added w k)).card ≤ (positiveSites w).card + 1 := by
  have hs : positiveSites (added w k) ⊆ insert 0 ((positiveSites w).map (Fin.succEmb m)) := by
    intro i hi
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i =>
      have h : w i ≠ 0 := (mem_filter.mp hi).2
      exact mem_insert_of_mem (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
  apply (card_le_card hs).trans
  simp

private theorem old_weight (w : PointWeight m) (k : ℕ) (A : Vertex (m+1)) :
    (old A).sum w = (A.val.erase 0).sum (added w k) := by
  have hs := sum_map (old A) (Fin.succEmb m) (added w k)
  rw [old_map] at hs
  exact hs.symm

/-- Old vertices keep their palettes. New vertices may use every colour
missing from the complementary restriction. -/
private def extend (P : PaletteAssignment m t) : PaletteAssignment (m+1) t :=
  fun A => if h : 0 ∈ A.val then (visible P (old A)ᶜ)ᶜ else P ⟨old A,old_five A h⟩

private theorem separated_extend (P : PaletteAssignment m t) (hp : Separated P) :
    Separated (extend P) := by
  intro A B hab
  have h := old_adj hab
  unfold extend
  split <;> split
  · next ha hb => exact False.elim (disjoint_left.mp hab ha hb)
  · next _ hb =>
    have hsub := inclusion P ⟨old B,old_five B hb⟩
      (subset_compl_iff_disjoint_right.mpr h.symm)
    exact disjoint_left.mpr fun _ hc hd => mem_compl.mp hc (hsub hd)
  · next ha _ =>
    have hsub := inclusion P ⟨old A,old_five A ha⟩ (subset_compl_iff_disjoint_right.mpr h)
    exact disjoint_left.mpr fun _ hc hd => mem_compl.mp hd (hsub hc)
  · exact hp h

end Visibility

namespace Visibility

private theorem extend_demand (w : PointWeight m) (P : PaletteAssignment m t)
    (hd : ∀ A, weightedDemand 1 w A ≤ (P A).card)
    (hs : ∀ R : Finset (Fin m), R.card = 4 → (visible P Rᶜ).card < m-8 + Rᶜ.sum w)
    (k : ℕ) (ht : t = m-8 + (∑ i,w i) + k) :
    shortfall (weightedDemand 1 (added w k)) (extend P) = 0 := by
  refine sum_eq_zero fun A _ => Nat.sub_eq_zero_of_le ?_
  have hw := old_weight w k A
  by_cases ha : 0 ∈ A.val
  · rw [extend,dite_eq_left ha,card_compl,Fintype.card_fin]
    have hR := hs (old A) (old_four A ha)
    have hc : (old A).sum w + (old A)ᶜ.sum w = ∑ i,w i := sum_add_sum_compl (old A) w
    have he : (A.val.erase 0).sum (added w k) + k = A.val.sum (added w k) :=
      sum_erase_add A.val (added w k) ha
    unfold weightedDemand
    omega
  · rw [extend,dite_eq_right ha]
    have he := hd ⟨old A,old_five A ha⟩
    change 1 + (old A).sum w ≤ _ at he
    rw [erase_eq_of_notMem ha] at hw
    exact le_trans (Nat.add_le_add_left hw.symm.le _) he

private theorem padded_visible {u : ℕ} (P : PaletteAssignment m t) (e : Fin t ↪ Fin u)
    (U : Finset (Fin m)) :
    visible (fun A => (P A).map e) U = (visible P U).map e := by
  ext c
  simp only [visible,mem_biUnion,mem_map]
  constructor
  · rintro ⟨A,hA,d,hd,rfl⟩
    exact ⟨d,⟨A,hA,hd⟩,rfl⟩
  · rintro ⟨d,⟨A,hA,hd⟩,rfl⟩
    exact ⟨A,hA,d,hd,rfl⟩

/-- Padding by §m-8+D§ allows us to assign the original universe size
as the new point's weight, even when some original colours are unused. -/
theorem of_formula (h : SupportFormula (j+1)) : Visibility j := by
  intro m t hm w hw P hp hd
  by_contra! hs
  let u := m-8 + (∑ i,w i) + t
  let e := Fin.castLEEmb (show t ≤ u by unfold u; omega)
  let Q : PaletteAssignment m u := fun A => (P A).map e
  have hq : Separated Q := fun _ _ ha => (disjoint_map e).mpr (hp ha)
  have hd' (A) : weightedDemand 1 w A ≤ (Q A).card := by simpa [Q] using hd A
  have hs' (R : Finset (Fin m)) (hr : R.card = 4) :
      (visible Q Rᶜ).card < m-8 + Rᶜ.sum w := by
    unfold Q
    rw [padded_visible,card_map]
    exact hs R hr
  obtain ⟨T,hT⟩ := trim_lossless _ (extend Q) (separated_extend Q hq)
    (extend_demand w Q hd' hs' t rfl)
  have := (h (by omega) (added w t) ((added_support w t).trans (Nat.succ_le_succ hw))).2 T hT
  rw [added_sum] at this
  unfold u at this
  omega

end Visibility

theorem visibility_iff (j : ℕ) : Visibility j ↔ SupportFormula (j+1) :=
  ⟨Visibility.formula,Visibility.of_formula⟩

theorem visibility_three : Visibility 3 := by
  apply Visibility.of_formula
  intro n hn w hw
  have ht := support_four_weighted hn w hw 1 (by decide) (by decide)
  rwa [show (∑ i,w i)+(n-10)+2*1 = n-8 + ∑ i,w i by omega] at ht

theorem Full.visibility (h : Full) (j : ℕ) : Visibility j := by
  apply Visibility.of_formula
  intro n hn w _
  have ht := h hn w 0 1 (by decide) (by decide)
  rwa [show 5*0+1 = 1 by decide,show target w 0 1 = n-8 + ∑ i,w i by
    simp only [target,Nat.mul_zero]; omega] at ht

private theorem support_others (w : PointWeight n) (x : Fin n) :
    (positiveSites w).card - 1 + w x ≤ ∑ i,w i := by
  have hpos (i : Fin n) (hi : i ∈ positiveSites w) : w i ≠ 0 := (mem_filter.mp hi).2
  unfold PointWeight at w
  have he := sum_erase_add univ w (mem_univ x)
  rw [← he]
  apply Nat.add_le_add_right
  calc
    _ ≤ ((positiveSites w).erase x).card := by
      by_cases hx : x ∈ positiveSites w
      · rw [card_erase_of_mem hx]
      · rw [erase_eq_of_notMem hx]; omega
    _ = ∑ _i ∈ (positiveSites w).erase x, 1 := by simp
    _ ≤ ∑ i ∈ (positiveSites w).erase x, w i := by
      apply sum_le_sum
      intro i hi
      have h := hpos i (mem_of_mem_erase hi)
      omega
    _ ≤ _ := sum_le_sum_of_subset (erase_subset_erase _ (subset_univ _))

/-- Each extra unit in the support threshold trades against one unit of
maximum point weight, hence five units of uniform multiplicity. -/
theorem visibility_uniform_trade {j q : ℕ} (hjq : 12 ≤ j+q) :
    Full ↔ Visibility j ∧ UniformTests q := by
  refine ⟨fun h => ⟨h.visibility j,LastFamily.uniform (Full.last h) q⟩,?_⟩
  rintro ⟨h,ht⟩
  apply bounded_reduction
  intro n d hn hu _ hd _ w P hw hp _ _ _ _
  by_cases hs : (positiveSites w).card ≤ j+1
  · have := (h.formula (by omega) w hs).2 P hp
    omega
  have hq (i : Fin n) : w i ≤ q := by have := support_others w i; omega
  have hz : shortfall (weightedDemand 1 w) P = 0 := by simp [shortfall,hp.1]
  have := from_test (by omega) (ht.test hn hu) w hq P hp.2 hz
  omega

/-- In particular, local visibility at four positive points settles the
exception with a weight of nine at total weight thirteen. -/
theorem visibility_four_trade :
    LastFamily ↔ Visibility 4 ∧ UniformTests 8 :=
  full_iff_last.symm.trans (visibility_uniform_trade (by decide))

theorem last_iff_visibility_twelve : LastFamily ↔ Visibility 12 := by
  refine ⟨fun h => Full.visibility (full_iff_last.mpr h) 12, ?_⟩
  intro h
  apply Full.last
  apply (visibility_uniform_trade (j := 12) (q := 0) (by decide)).mpr
  refine ⟨h,?_⟩
  intro n hn _
  have ht := support_four_weighted (n := n) (by omega) (fun _ => 0) (by simp)
    1 (by decide) (by decide)
  rw [zero_demand,sum_const_zero,zero_add,show n-10+2*1 = n-8 by omega] at ht
  simpa using ht

theorem last_iff_visibility : LastFamily ↔ ∀ j, Visibility j :=
  ⟨fun h => Full.visibility (full_iff_last.mpr h),fun h => last_iff_visibility_twelve.mpr (h 12)⟩

end K5
