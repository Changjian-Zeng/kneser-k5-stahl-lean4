import K5.Request
import K5.FourPrefix
import K5.Omissions

/-!
# From a transversal cover bound to the twelve-point estimate

The only combinatorial hypothesis concerns permutations of the twelve
points and subsets of a fixed family of five-sets. It contains no
colourings or weights.
-/

namespace K5

open Finset

/-- No seven rows meet every copy of the 39 requests in a 192-row
template, with the position of the distinguished point prescribed. -/
def RequestCover : Prop :=
  ∃ T : ColorFamily 12, T.card = 192 ∧
    ∀ (y : Fin 12) (R : ColorFamily 12), R ⊆ T → R.card < 8 →
      ∃ σ : Equiv.Perm (Fin 12), σ 0 = y ∧
        ∀ A ∈ V0, relabel σ A ∈ T ∧ relabel σ A ∉ R

/-- For a point-transitive template it suffices to do the cover check
with the distinguished image fixed at zero. -/
theorem RequestCover.of_transitive (T : ColorFamily 12) (ht : T.card = 192)
    (hs : ∀ y : Fin 12, ∃ σ : Equiv.Perm (Fin 12), σ 0 = y ∧
      ∀ A ∈ T, relabel σ A ∈ T)
    (h0 : ∀ R : ColorFamily 12, R ⊆ T → R.card < 8 →
      ∃ τ : Equiv.Perm (Fin 12), τ 0 = 0 ∧
        ∀ A ∈ V0, relabel τ A ∈ T ∧ relabel τ A ∉ R) : RequestCover := by
  refine ⟨T,ht,?_⟩
  intro y R _ hr
  obtain ⟨σ,hσ,hT⟩ := hs y
  let U := T.filter fun A => relabel σ A ∈ R
  have hu : U.card ≤ R.card := by
    rw [← card_map (relabelEquiv σ).toEmbedding]
    apply card_le_card
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_map.mp ha
    exact (mem_filter.mp hb).2
  obtain ⟨τ,hτ,hv⟩ := h0 U (filter_subset _ _) (hu.trans_lt hr)
  refine ⟨τ.trans σ,by simp [hτ,hσ],?_⟩
  intro A ha
  rw [← relabel_trans]
  obtain ⟨ht',hu'⟩ := hv A ha
  exact ⟨hT _ ht',fun h => hu' (mem_filter.mpr ⟨ht',h⟩)⟩

private theorem request_relabel (x : Fin 12) (P : PaletteAssignment 12 4)
    (hp : Separated P) (σ : Equiv.Perm (Fin 12)) (he : σ 0 = x) :
    ∃ A ∈ V0, (P (relabel σ A)).card <
      weightedDemand 1 (fun i => if i = x then 1 else 0) (relabel σ A) := by
  let Q := fun A => P (relabel σ A)
  have hq : Separated Q := fun _ _ h => hp ((relabel_adj σ).mpr h)
  obtain ⟨A,ha,h⟩ := request_obstruction Q hq
  refine ⟨A,ha,?_⟩
  subst x
  simpa [Q,weightedDemand,relabel] using h

/-- Every distinguished point has at least 33 deficient vertices.
The factor is `8·792 / 192`, by averaging over all point permutations. -/
theorem request_deficient (h : RequestCover) (x : Fin 12)
    (P : PaletteAssignment 12 4) (hp : Separated P) :
    33 ≤ (univ.filter fun A : Vertex 12 => (P A).card <
      weightedDemand 1 (fun i => if i = x then 1 else 0) A).card := by
  obtain ⟨T,ht,hs⟩ := h
  let bad := fun A => (P A).card < weightedDemand 1 (fun i => if i = x then 1 else 0) A
  let f := fun A => if bad A then 1 else 0
  have hit (σ : Equiv.Perm (Fin 12)) : 8 ≤ ∑ i : T, f (relabel σ i.val) := by
    rw [sum_coe_sort T (fun A => f (relabel σ A))]
    unfold f
    rw [sum_boole,Nat.cast_id]
    by_contra! hr
    obtain ⟨τ,hτ,hv⟩ := hs (σ.symm x) _ (filter_subset _ _) hr
    obtain ⟨A,ha,hbad⟩ := request_relabel x P hp (τ.trans σ) (by simp [hτ])
    rw [← relabel_trans] at hbad
    obtain ⟨haT,haR⟩ := hv A ha
    exact haR (mem_filter.mpr ⟨haT,hbad⟩)
  have htotal := average_template (fun i : T => i.val) f 8 hit
  unfold f at htotal
  rw [Fintype.card_coe,ht,show Nat.choose 12 5 = 792 by decide,sum_boole,Nat.cast_id] at htotal
  change 33 ≤ (univ.filter fun A => bad A).card
  omega

theorem unit12_of_request_cover (h : RequestCover) : Prefix.Unit12 := by
  intro x P hp
  apply (request_deficient h x P hp).trans
  rw [card_filter,shortfall]
  apply sum_le_sum
  intro A _
  split <;> omega

end K5
