import K5.GraphPackets
import K5.CliqueBase

/-! ## Incidence and excess at the zero-weight restriction -/

namespace K5.GraphBound

open Finset

variable {n t : ℕ}

def count (T : Fin t → ColorFamily n) (A : Vertex n) :=
  (univ.filter fun c => A ∈ T c).card

def mark (B : ColorFamily n) (A : Vertex n) := if A ∈ B then 1 else 0

theorem sum_count (T : Fin t → ColorFamily n) :
    (∑ A, count T A) = ∑ c, (T c).card := by
  simp only [count,card_filter]
  rw [sum_comm]
  simp

theorem sum_mark (B : ColorFamily n) : (∑ A, mark B A) = B.card := by
  simp [mark]

variable (V : Finset (Fin n)) (p : Fin t → Packet n)

def edges := univ.biUnion fun c => (p c).edges

def independent := lift ((V.powersetCard 5).filter fun A => ∀ e ∈ edges p, ¬e ⊆ A)

def total (c : Fin t) := (p c).full
def retained (c : Fin t) := (p c).rest ∩ within V
def used (c : Fin t) := cover V (p c).edges

theorem no_edge (A : Vertex n) (ha : A ∈ independent V p)
    (c : Fin t) : A ∈ within V ∧ A ∉ cover univ (p c).edges := by
  obtain ⟨h,h'⟩ := mem_filter.mp (mem_lift.mp ha)
  refine ⟨mem_filter.mpr ⟨mem_univ _,(mem_powersetCard.mp h).1⟩,?_⟩
  intro hA
  obtain ⟨e,he,hs⟩ := (mem_filter.mp hA).2
  exact h' e (mem_biUnion.mpr ⟨c,mem_univ _,he⟩) hs

theorem used_sub (c : Fin t) : used V p c ⊆ total p c := by
  intro A hA
  obtain ⟨_,h⟩ := mem_filter.mp hA
  exact mem_union_left _
    (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,subset_univ _⟩,h⟩)

theorem count_main (w : PointWeight n) (P : PaletteAssignment n t)
    (hz : shortfall (weightedDemand 1 w) P = 0)
    (hd : ∀ c, Good V (colorClass P c) (p c)) (A : Vertex n) :
    weightedDemand 1 w A ≤ count (total p) A := by
  have h := single_le_sum (f := fun B => weightedDemand 1 w B - (P B).card)
    (fun _ _ => Nat.zero_le _) (mem_univ A)
  unfold shortfall at hz
  refine le_trans (show weightedDemand 1 w A ≤ (P A).card by omega) (card_le_card ?_)
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,(hd c).2.2.1 ((mem_colorClass_iff _ _ _).mpr hc)⟩

theorem count_rest (w : PointWeight n) (P : PaletteAssignment n t)
    (hz : shortfall (weightedDemand 1 w) P = 0)
    (hd : ∀ c, Good V (colorClass P c) (p c)) (A : Vertex n) :
    mark (independent V p) A ≤ count (retained V p) A := by
  unfold mark
  split
  next ha =>
    have h : 0 < count (total p) A :=
      lt_of_lt_of_le (by unfold weightedDemand; omega) (count_main V p w P hz hd A)
    obtain ⟨c,hc⟩ := card_pos.mp h
    obtain ⟨hv,hn⟩ := no_edge V p A ha c
    exact card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,
      mem_inter.mpr ⟨(mem_union.mp (mem_filter.mp hc).2).resolve_left hn,hv⟩⟩⟩
  next => exact Nat.zero_le _

theorem pointwise (w : PointWeight n) (P : PaletteAssignment n t)
    (hz : shortfall (weightedDemand 1 w) P = 0)
    (hd : ∀ c, Good V (colorClass P c) (p c))
    (hv : ∀ i ∈ V, w i = 0) (A : Vertex n) :
    weightedDemand 1 w A + count (used V p) A + mark (independent V p) A ≤
      count (total p) A + mark (within V) A := by
  have main := count_main V p w P hz hd A
  by_cases h : A ∈ independent V p
  · have hu : count (used V p) A = 0 := by
      rw [count,card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro c hc
      have h' := (mem_filter.mp (mem_filter.mp hc).2).2
      exact (no_edge V p A h c).2
        (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,subset_univ _⟩,h'⟩)
    have hi := (mem_powersetCard.mp (mem_filter.mp (mem_lift.mp h)).1).1
    have he : A ∈ within V := mem_filter.mpr ⟨mem_univ _,hi⟩
    simp [mark,h,he,hu,main]
  rw [mark,ite_eq_right h, Nat.add_zero]
  by_cases he : A ∈ within V
  · have hu : count (used V p) A ≤ count (total p) A :=
      card_le_card fun c hc => mem_filter.mpr
        ⟨mem_univ _,used_sub V p c (mem_filter.mp hc).2⟩
    have hA := (mem_filter.mp he).2
    have hw : weightedDemand 1 w A = 1 := by
      rw [weightedDemand,sum_eq_zero (fun i hi => hv i (hA hi)),Nat.add_zero]
    rw [mark,ite_eq_left he,hw]
    omega
  · have hu : count (used V p) A = 0 := by
      rw [count,card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro c hc
      exact he (mem_filter.mp (mem_filter.mp hc).2).1
    simpa [mark,he,hu] using main

def edgeTotal := ∑ c, edgeCount V (p c).edges

def bigCount := (univ.filter fun c => (p c).big).card

theorem edge_le : edgeCount V (edges p) ≤ edgeTotal V p := by
  let F := fun c => (p c).edges.filter fun e => e ⊆ V
  have he : ((edges p).filter fun e => e ⊆ V) ⊆ univ.biUnion F := by
    intro e he
    obtain ⟨hc,hs⟩ := mem_filter.mp he
    obtain ⟨c,hu,h⟩ := mem_biUnion.mp hc
    exact mem_biUnion.mpr ⟨c,hu,mem_filter.mpr ⟨h,hs⟩⟩
  exact (card_le_card he).trans card_biUnion_le

theorem sum_bool (a b : ℕ) :
    (∑ c, if (p c).big then a else b) = (t-bigCount p)*b + bigCount p*a := by
  let T := univ.filter fun c => (p c).big
  have he : Tᶜ.card = t - bigCount p := by rw [card_compl,Fintype.card_fin]; rfl
  let f := fun c => if (p c).big then a else b
  have ht : T.sum f = bigCount p*a := by
    calc
      _ = ∑ _ ∈ T, a := sum_congr rfl fun c hc => ite_eq_left (mem_filter.mp hc).2
      _ = _ := by simp [T,bigCount]
  have ht' : Tᶜ.sum f = (t-bigCount p)*b := by
    calc
      _ = ∑ _ ∈ Tᶜ, b := sum_congr rfl fun c hc =>
        ite_eq_right (fun h => (mem_compl.mp hc) (mem_filter.mpr ⟨mem_univ _,h⟩))
      _ = _ := by simp [sum_const,he]
  rw [← ht,← ht',add_comm,sum_add_sum_compl]

theorem account {d : ℕ} (w : PointWeight n) (P : PaletteAssignment n t)
    (hw : (∑ i,w i) = d) (hz : shortfall (weightedDemand 1 w) P = 0)
    (hd : ∀ c, Good V (colorClass P c) (p c))
    (hv : ∀ i ∈ V, w i = 0) :
    edgeTotal V p ≤ 5*t ∧ bigCount p ≤ t ∧
    (independent V p).card ≤ t*(n-4) + bigCount p*F V.card ∧
    5*(n.choose 5 + (n-1).choose 4*d + (independent V p).card) +
      edgeTotal V p*(H V.card-1) ≤
      5*((t-bigCount p)*(H n+(n-4)) + bigCount p*F n + V.card.choose 5) := by
  have hedge : edgeTotal V p ≤ 5*t := by
    have h := sum_le_sum (s := univ) (f := fun c => edgeCount V (p c).edges)
      (g := fun _ => 5) fun c _ => (card_filter_le _ _).trans (hd c).2.1
    simpa [edgeTotal,mul_comm t 5] using h
  refine ⟨hedge,?_,?_,?_⟩
  · simpa [bigCount] using card_filter_le (univ : Finset (Fin t)) (fun c => (p c).big)
  · have h := sum_le_sum (s := univ) fun A _ => count_rest V p w P hz hd A
    rw [sum_mark,sum_count] at h
    apply h.trans
    have hs := sum_le_sum (s := univ) fun c _ => (hd c).2.2.2.2.1
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,sum_bool] at hs
    simpa [retained] using hs
  · have h := sum_le_sum (s := univ) fun A _ => pointwise V p w P hz hd hv A
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_mark,sum_mark,
      within_card,sum_count,sum_count,weightedDemand_sum_closed,hw,Nat.mul_one] at h
    have h1 := sum_le_sum (s := univ) fun c _ => (hd c).2.2.2.1
    rw [sum_bool] at h1
    have h2 := sum_le_sum (s := univ) fun c _ => (hd c).2.2.2.2.2
    rw [← mul_sum,← sum_mul] at h2
    unfold edgeTotal
    unfold used total at h
    omega

theorem zero_points {d : ℕ} (w : PointWeight n) (hw : (∑ i,w i) = d) :
    ∃ U : Finset (Fin n), U.card = n-d ∧ ∀ i ∈ U, w i = 0 := by
  unfold PointWeight at w
  let Z := univ.filter fun i => w i ≠ 0
  have hz : Z.card ≤ d := by
    have h := sum_le_sum (s := Z) (f := fun _ => 1) (g := w) fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2
    have he : (∑ i ∈ Z, w i) = d := (sum_filter_ne_zero univ).trans hw
    simpa [he] using h
  have hcard : n-d ≤ Zᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨U,hu,hU⟩ := exists_subset_card_eq hcard
  exact ⟨U,hU,fun i hi => by
    by_contra hn
    exact (mem_compl.mp (hu hi)) (mem_filter.mpr ⟨mem_univ _,hn⟩)⟩


end K5.GraphBound
