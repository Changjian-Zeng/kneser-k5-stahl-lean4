import K5.Weighted.Shortfall
import K5.Schrijver.Chromatic
import Mathlib.Data.Fintype.Perm

namespace K5

variable {n : ℕ}

def relabel (σ : Equiv.Perm (Fin n)) (A : Vertex n) : Vertex n :=
  ⟨A.val.map σ.toEmbedding, by rw [Finset.card_map, A.property]⟩

theorem relabel_adj (σ : Equiv.Perm (Fin n)) {A B : Vertex n} :
    KneserAdj (relabel σ A) (relabel σ B) ↔ KneserAdj A B :=
  Finset.disjoint_map σ.toEmbedding

theorem relabel_trans (σ τ : Equiv.Perm (Fin n)) (A : Vertex n) :
    relabel σ (relabel τ A) = relabel (τ.trans σ) A := by
  apply Subtype.ext
  exact Finset.map_map _ _ _

def relabelEquiv (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Vertex n) where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv A := by
    apply Subtype.ext
    ext x
    simp [relabel]
  right_inv A := by
    apply Subtype.ext
    ext x
    simp [relabel]

/-- Extend a bijection on the two five-sets by a bijection of their complements. -/
theorem relabel_exists (A B : Vertex n) : ∃ σ, relabel σ A = B := by
  let p := fun x => x ∈ A.val
  let q := fun x => x ∈ B.val
  have h : Fintype.card {x // p x} = Fintype.card {x // q x} := by
    simp [p, q, A.property, B.property]
  let e := Fintype.equivOfCardEq h
  let d := Fintype.equivOfCardEq (show Fintype.card {x // ¬ p x} =
      Fintype.card {x // ¬ q x} by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h])
  refine ⟨Equiv.subtypeCongr e d, Subtype.ext ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    change q (Equiv.subtypeCongr e d x)
    have hp : p x := hx
    simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hp]
    exact (e ⟨x,hp⟩).property
  · rw [(relabel _ _).property, B.property]

/-- The orbit sum does not depend on the chosen five-set. -/
theorem orbit_uniform (f : Vertex n → ℕ) (A B : Vertex n) :
    (∑ σ : Equiv.Perm (Fin n), f (relabel σ A)) =
      ∑ σ : Equiv.Perm (Fin n), f (relabel σ B) := by
  obtain ⟨τ, rfl⟩ := relabel_exists A B
  simp_rw [relabel_trans]
  let E : Equiv.Perm (Equiv.Perm (Fin n)) :=
    ⟨fun σ => τ.trans σ, fun σ => τ.symm.trans σ,
      fun σ => by ext; simp, fun σ => by ext; simp⟩
  exact (Equiv.sum_comp E (fun σ => f (relabel σ A))).symm

theorem orbit_mass (f : Vertex n → ℕ) (A : Vertex n) :
    n.choose 5 * (∑ σ : Equiv.Perm (Fin n), f (relabel σ A)) =
      Fintype.card (Equiv.Perm (Fin n)) * ∑ B, f B := by
  calc
    _ = ∑ _B : Vertex n, ∑ σ : Equiv.Perm (Fin n), f (relabel σ A) := by
      simp
    _ = ∑ B : Vertex n, ∑ σ : Equiv.Perm (Fin n), f (relabel σ B) :=
      Finset.sum_congr rfl fun B _ => orbit_uniform f A B
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ B, f (relabel σ B) := Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin n), ∑ B, f B :=
      Finset.sum_congr rfl fun σ _ => Equiv.sum_comp (relabelEquiv σ) f
    _ = _ := by simp

/-- A local lower bound valid for every relabelling implies a global density bound.
The template may have repeated slots. -/
theorem average_template {ι : Type} [Fintype ι] (v : ι → Vertex n)
    (f : Vertex n → ℕ) (k : ℕ)
    (hit : ∀ σ : Equiv.Perm (Fin n), k ≤ ∑ i, f (relabel σ (v i))) :
    n.choose 5 * k ≤ Fintype.card ι * ∑ A, f A := by
  let G := Equiv.Perm (Fin n)
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card G) _ Fintype.card_pos
  calc
    _ = n.choose 5 * ∑ _σ : G, k := by simp [Nat.mul_left_comm]
    _ ≤ n.choose 5 * ∑ σ : G, ∑ i, f (relabel σ (v i)) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum fun σ _ => hit σ)
    _ = ∑ i, n.choose 5 * ∑ σ : G, f (relabel σ (v i)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ _i : ι, Fintype.card G * ∑ A, f A :=
      Finset.sum_congr rfl fun i _ => orbit_mass f (v i)
    _ = _ := by simp [Nat.mul_left_comm]

/-- Cyclically stable five-subsets in the standard order. -/
def stableBoard (m : ℕ) :=
  ((Finset.univ : Finset (Fin m)).powersetCard 5).filter fun A =>
    ∀ i ∈ A, ∀ j ∈ A, i.val + 1 ≠ j.val ∧ (i.val + 1 = m → j.val ≠ 0)

def boardVertex (i : ↥(stableBoard n)) : Vertex n :=
  ⟨i.val,(Finset.mem_powersetCard.mp (Finset.mem_filter.mp i.property).1).2⟩

/-- Every circular order witnesses a missing five-set at one color below
the ordinary chromatic number. -/
theorem board_misses (hn : 10 ≤ n)
    (P : PaletteAssignment n (n-10+1)) (hp : Separated P)
    (σ : Equiv.Perm (Fin n)) : ∃ i : ↥(stableBoard n), P (relabel σ (boardVertex i)) = ∅ := by
  classical
  by_contra! h
  let V := {A : Finset (Fin n) // A.card = 5 ∧ Schrijver.IsCyclicStable A}
  let v : V → ↥(stableBoard n) := fun A => ⟨A.val,Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.property.1⟩,A.property.2⟩⟩
  have hnemp (A : V) : (P (relabel σ (boardVertex (v A)))).Nonempty :=
    h _
  let χ := fun A : V => (hnemp A).choose
  obtain ⟨A,B,hadj,heq⟩ := Schrijver.schrijver_chromatic_lower_bound
    (n := n) (k := 5) (by decide) hn χ
  have hsep := hp ((relabel_adj σ (A := boardVertex (v A))
    (B := boardVertex (v B))).mpr hadj)
  have hmem : χ A ∈ P (relabel σ (boardVertex (v A))) := (hnemp A).choose_spec
  rw [heq] at hmem
  exact Finset.disjoint_left.mp hsep hmem (hnemp B).choose_spec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem stableBoard_twelve : (stableBoard 12).card = 36 := by decide +kernel

/-- Three intersecting color classes miss at least twenty-two vertices.
We average a missing vertex over all relabelings of the stable graph. -/
theorem three_miss (P : PaletteAssignment 12 3) (hp : Separated P) :
    22 ≤ shortfall (weightedDemand 1 (fun _ => 0)) P := by
  let f := fun A => weightedDemand 1 (fun _ : Fin 12 => 0) A - (P A).card
  have hhit (σ : Equiv.Perm (Fin 12)) : 1 ≤ ∑ i : ↥(stableBoard 12), f (relabel σ (boardVertex i)) := by
    obtain ⟨i,hi⟩ := board_misses (by decide : 10 ≤ 12) P hp σ
    have hle := Finset.single_le_sum
      (f := fun j => f (relabel σ (boardVertex j))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    apply le_trans _ hle
    simp [f,weightedDemand,hi]
  have h := average_template (boardVertex (n := 12)) f 1 hhit
  rw [Fintype.card_coe,stableBoard_twelve,show Nat.choose 12 5 = 792 by decide] at h
  change 22 ≤ ∑ A, f A
  omega

end K5
