import K5.Reduction

/-!
# Merging colors with single exceptions

At a positive-weight point, two distinct exceptional vertices of
singleton-exception colors cannot intersect. Several colors may have
the same exceptional vertex; its demand controls their multiplicity.
-/

namespace K5

open Finset

namespace Merge

variable {n d t : ℕ} {w : PointWeight n} {P : PaletteAssignment n t}

private theorem center (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hq : IsWeightedColoring (weightedDemand 1 w) P) (x : Fin n) (hx : 1 ≤ w x)
    (ih : Credit.Bound 1 n (n-9+(d-1)) (d-1) 0 1)
    (c : Fin t) (hc : ∀ A, c ∈ P A → x ∈ A.val) : False := by
  let v : PointWeight n := fun i => w i - (if x = i then 1 else 0)
  have he : ∀ i, v i + (if x = i then 1 else 0) = w i := by
    intro i
    unfold v
    by_cases h : x = i
    · subst i; simp; omega
    · simp [h]
  have hv : (∑ i,v i) + 1 = d := by
    have h := sum_congr (s₁:=univ) rfl (fun i _ => he i)
    rw [sum_add_distrib,sum_ite_eq,hw] at h
    simpa using h
  let U := univ.erase c
  have hu : U.card = n-9+(d-1) := by
    unfold U
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  let E := (equivFinOfCardEq hu).symm
  let g : Fin (n-9+(d-1)) ↪ Fin t := ⟨fun i => (E i).val,fun _ _ h => E.injective (Subtype.ext h)⟩
  have hg : univ.map g = U := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      exact (E i).property
    · rw [card_map,card_univ,Fintype.card_fin,hu]
  have hr : removed g = {c} := by ext; simp [removed,hg,U]
  let e := Function.Embedding.refl (Fin n)
  have hf : Fits w v e g (fun _ => x) := by
    intro i
    rw [hr,card_filter,sum_singleton]
    exact (he i).le
  have h := (ih.shortfall v _ (by omega) (Separated.restrict hq.2 e g)).trans
    (restrict_shortfall 1 P hf)
  have hz : exceptions P (fun _ => x) c = 0 := by
    unfold exceptions
    rw [card_eq_zero,filter_eq_empty_iff]
    exact fun A hA => not_not.mpr (hc A ((mem_colorClass_iff _ _ _).mp hA))
  simp [hr,hz,shortfall,hq.1] at h

private def move (c r : Fin t) (U : Finset (Fin t)) :=
  if c ∈ U ∧ r ∉ U then insert r (U.erase c) else U

private theorem move_card (c r : Fin t) (U : Finset (Fin t)) :
    (move c r U).card = U.card := by
  unfold move
  split
  next h =>
    rw [card_insert_of_notMem (fun hr => h.2 (mem_of_mem_erase hr)),card_erase_of_mem h.1]
    have := card_pos.mpr (show U.Nonempty from ⟨c,h.1⟩)
    omega
  next => rfl

private theorem move_left {c r : Fin t} (h : c ≠ r) (U : Finset (Fin t)) :
    c ∈ move c r U ↔ c ∈ U ∧ r ∈ U := by
  unfold move
  split
  next hh => simp [h,hh.2]
  next hh => exact ⟨fun hc => ⟨hc,Classical.byContradiction fun hr => hh ⟨hc,hr⟩⟩,And.left⟩

private theorem move_right (c r : Fin t) (U : Finset (Fin t)) :
    r ∈ move c r U ↔ c ∈ U ∨ r ∈ U := by
  unfold move
  split
  next h => simp [h.1]
  next h =>
    exact ⟨Or.inr,fun hr => hr.elim (fun hc => Classical.byContradiction fun hn => h ⟨hc,hn⟩) id⟩

private theorem move_other {a c r : Fin t} (hc : a ≠ c) (hr : a ≠ r) (U : Finset (Fin t)) :
    a ∈ move c r U ↔ a ∈ U := by unfold move; split <;> simp [hc,hr]

def singletonAt (P : PaletteAssignment n t) (x : Fin n) (c : Fin t) (A : Vertex n) :=
  ((colorClass P c).filter fun U => x ∉ U.val) = {A}

theorem singletonAt.at_vertex {A : Vertex n} {x : Fin n} {c : Fin t} (h : singletonAt P x c A) :
    c ∈ P A ∧ x ∉ A.val := by
  have hh : A ∈ ((colorClass P c).filter fun U => x ∉ U.val) := h.symm ▸ mem_singleton_self A
  exact ⟨(mem_colorClass_iff _ _ _).mp (mem_filter.mp hh).1,(mem_filter.mp hh).2⟩

theorem singletonAt.only {A B : Vertex n} {x : Fin n} {c : Fin t}
    (h : singletonAt P x c A) (hc : c ∈ P B) (hx : x ∉ B.val) : B = A := by
  apply mem_singleton.mp
  rw [← show ((colorClass P c).filter fun U => x ∉ U.val) = {A} from h]
  exact mem_filter.mpr ⟨(mem_colorClass_iff _ _ _).mpr hc,hx⟩

/-- Keeping the union off the center and the intersection through
the center creates a color supported at the center alone. -/
theorem incompatible (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hq : IsWeightedColoring (weightedDemand 1 w) P) (x : Fin n) (hx : 1 ≤ w x)
    (ih : Credit.Bound 1 n (n-9+(d-1)) (d-1) 0 1)
    {A B : Vertex n} {c r : Fin t} (hc : singletonAt P x c A)
    (hr : singletonAt P x r B) (hne : A ≠ B) : Disjoint A.val B.val := by
  have hcr : c ≠ r := fun h => hne (hr.only (h ▸ hc.at_vertex.1) hc.at_vertex.2)
  by_contra hbad
  let Q : PaletteAssignment n t := fun U =>
    if x ∈ U.val then move r c (P U) else move c r (P U)
  have centered (U : Vertex n) (hu : c ∈ Q U) : x ∈ U.val := by
    by_contra hx'
    rw [show Q U = move c r (P U) by simp [Q,hx']] at hu
    obtain ⟨hu,hv⟩ := (move_left hcr _).mp hu
    exact hne ((hc.only hu hx').symm.trans (hr.only hv hx'))
  have retained (U : Vertex n) (hu : r ∈ Q U) :
      (c ∈ P U ∨ r ∈ P U) ∧ (x ∈ U.val → c ∈ P U ∧ r ∈ P U) := by
    by_cases h : x ∈ U.val
    · rw [show Q U = move r c (P U) by simp [Q,h]] at hu
      obtain ⟨hr,hc⟩ := (move_left hcr.symm _).mp hu
      exact ⟨Or.inr hr,fun _ => ⟨hc,hr⟩⟩
    · rw [show Q U = move c r (P U) by simp [Q,h]] at hu
      exact ⟨(move_right c r _).mp hu,fun h' => (h h').elim⟩
  refine center ht hw (P:=Q) ⟨?_,?_⟩ x hx ih c centered
  · intro U
    unfold Q
    split <;> rw [move_card,hq.1]
  intro U V huv
  refine disjoint_left.mpr ?_
  intro a hua hva
  by_cases hca : a = c
  · subst a
    exact disjoint_left.mp huv (centered U hua) (centered V hva)
  by_cases hra : a = r
  · subst a
    obtain ⟨hu,hu'⟩ := retained U hua
    obtain ⟨hv,hv'⟩ := retained V hva
    have hab := disjoint_left.mp (hq.2 huv)
    by_cases hU : x ∈ U.val
    · exact hv.elim (hab (hu' hU).1) (hab (hu' hU).2)
    by_cases hV : x ∈ V.val
    · exact hu.elim (fun h => hab h (hv' hV).1) (fun h => hab h (hv' hV).2)
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hab hu hv
    · exact hbad (by rw [← hc.only hu hU,← hr.only hv hV]; exact huv)
    · exact hbad (by rw [← hc.only hv hV,← hr.only hu hU]; exact Disjoint.symm huv)
    · exact hab hu hv
  have hother (W : Vertex n) : a ∈ Q W ↔ a ∈ P W := by
    unfold Q
    split
    · exact move_other hra hca _
    · exact move_other hca hra _
  exact disjoint_left.mp (hq.2 huv) ((hother U).mp hua) ((hother V).mp hva)

end Merge

/-- The exceptional five-sets are disjoint when different. Their
weights account for all possible repetitions among the colors. -/
theorem lone_count {n d : ℕ} (w : PointWeight n) (P : PaletteAssignment n (n-9+d))
    (hw : (∑ i,w i) = d) (hq : IsWeightedColoring (weightedDemand 1 w) P)
    (x : Fin n) (hx : 1 ≤ w x) (ih : Credit.Bound 1 n (n-9+(d-1)) (d-1) 0 1) :
    5 * (univ.filter fun c => ((colorClass P c).filter fun A => x ∉ A.val).card = 1).card + 1 ≤
      n + 5*(d-w x) := by
  classical
  let S := univ.filter fun c => ((colorClass P c).filter fun A => x ∉ A.val).card = 1
  let F := (univ : ColorFamily n).filter fun A => ∃ c, Merge.singletonAt P x c A
  have pair : Set.PairwiseDisjoint (F : Set (Vertex n)) Subtype.val := by
    intro A hA B hB hne
    obtain ⟨c,hc⟩ := (mem_filter.mp hA).2
    obtain ⟨r,hr⟩ := (mem_filter.mp hB).2
    exact Merge.incompatible rfl hw hq x hx ih hc hr hne
  have hsub : F.biUnion Subtype.val ⊆ univ.erase x := by
    intro i hi
    obtain ⟨A,hA,hi⟩ := mem_biUnion.mp hi
    obtain ⟨c,hc⟩ := (mem_filter.mp hA).2
    exact mem_erase.mpr ⟨fun e => hc.at_vertex.2 (e ▸ hi),mem_univ _⟩
  have hsize : F.card * 5 ≤ n - 1 := by
    have h := card_le_card hsub
    rw [card_biUnion pair,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    simpa [show ∀ A : Vertex n, A.val.card = 5 from fun A => A.property] using h
  have hsum : (∑ A ∈ F,A.val.sum w) ≤ d - w x := by
    unfold PointWeight at w
    have h := sum_le_sum_of_subset (f:=w) hsub
    rw [sum_biUnion pair] at h
    have := sum_erase_add univ w (mem_univ x)
    exact h.trans (by omega)
  have hc : S.card ≤ ∑ A ∈ F, (P A).card := by
    have hh : S ⊆ F.biUnion P := by
      intro c h
      obtain ⟨A,hA⟩ := card_eq_one.mp (mem_filter.mp h).2
      have h' : Merge.singletonAt P x c A := hA
      exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,c,h'⟩,h'.at_vertex.1⟩
    exact (card_le_card hh).trans card_biUnion_le
  simp_rw [hq.1,weightedDemand] at hc
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at hc
  change 5*S.card + 1 ≤ _
  have := x.isLt
  omega

end K5

