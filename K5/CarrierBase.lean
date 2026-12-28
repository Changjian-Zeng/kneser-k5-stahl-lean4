import K5.Four
import K5.Balance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Combinatorics.Hall.Finite

/-! Signed pairs of small sets and the supports of a projected
assignment. A chain with too few coordinates has a narrow top. -/

namespace K5.Pattern4
open Finset

abbrev Pair (m : ℕ) := Finset (Fin m) × Finset (Fin m)

variable {m t D : ℕ}

def Small (z : Pair m) : Prop :=
  Disjoint z.1 z.2 ∧ (z.1 ∪ z.2).Nonempty ∧ z.1.card ≤ 4 ∧ z.2.card ≤ 4

def Narrow (p : Pattern4 m t D) (z : Pair m) : Prop :=
  (p.S z.1 ∪ p.S z.2).card < D - 4 + (z.1.card + z.2.card)

theorem small_swap (z : Pair m) : Small z.swap ↔ Small z := by
  unfold Small
  simp only [Prod.fst_swap,Prod.snd_swap,disjoint_comm (a := z.2),
    union_comm z.2 z.1,and_comm (a := z.2.card ≤ 4)]

theorem Small.ne_swap {z : Pair m} (h : Small z) : z.swap ≠ z := by
  intro e
  have he : z.2 = z.1 := congrArg Prod.fst e
  have h1 := h.1
  have h2 := h.2.1
  rw [he] at h1 h2
  simp [disjoint_self.mp h1] at h2

def Chain (C : Finset (Pair m)) : Prop :=
  ∀ z ∈ C, ∀ y ∈ C, z ≤ y ∨ y ≤ z

def degree (z : Pair m) := z.1.card + z.2.card

private theorem degree_strict {x y : Pair m} (h : x ≤ y) (hle : degree y ≤ degree x) : x = y := by
  unfold degree at hle
  have h1 := card_le_card h.1
  have h2 := card_le_card h.2
  exact Prod.ext (eq_of_subset_of_card_le h.1 (by omega)) (eq_of_subset_of_card_le h.2 (by omega))

theorem Chain.separated {C : Finset (Pair m)} (h : Chain C) (hs : ∀ z ∈ C, Small z)
    (z : Pair m) (hz : z ∈ C) : z.swap ∉ C := by
  intro hz'
  have he : degree z.swap = degree z := Nat.add_comm _ _
  exact (hs z hz).ne_swap ((h _ hz' _ hz).elim
    (fun h' => degree_strict h' he.ge) (fun h' => (degree_strict h' he.le).symm))

theorem Chain.maximum {C : Finset (Pair m)} (h : Chain C) (hs : ∀ z ∈ C, Small z)
    (hc : C.Nonempty) : ∃ y ∈ C, (∀ z ∈ C, z ≤ y) ∧ C.card ≤ degree y := by
  obtain ⟨y,hy,hmax⟩ := exists_max_image C degree hc
  refine ⟨y,hy,?_,?_⟩
  · intro z hz
    exact (h z hz y hy).elim id (fun h' => (degree_strict h' (hmax z hz)).ge)
  have hsub : C.image degree ⊆ Finset.Icc 1 (degree y) := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have hp := card_pos.mpr (hs z hz).2.1
    rw [card_union_of_disjoint (hs z hz).1] at hp
    exact mem_Icc.mpr ⟨hp,hmax _ hz⟩
  have hi : (C.image degree).card = C.card := card_image_of_injOn fun x hx z hz e =>
    (h _ hx _ hz).elim (fun h' => degree_strict h' e.ge)
      (fun h' => (degree_strict h' e.le).symm)
  have hu := card_le_card hsub
  rwa [hi,Nat.card_Icc,Nat.add_sub_cancel] at hu

noncomputable def carrier (p : Pattern4 m t D) (π : Fin t → Fin (m-1)) (z : Pair m) :
    Finset (Fin (m-1)) := by
  classical
  exact if Small z then (p.S z.1 ∪ p.S z.2).image π else ∅

theorem carrier_swap (p : Pattern4 m t D) (π : Fin t → Fin (m-1)) (z : Pair m) :
    p.carrier π z.swap = p.carrier π z := by
  classical
  simp only [carrier,small_swap,Prod.fst_swap,Prod.snd_swap,union_comm (p.S z.2) (p.S z.1)]

theorem carrier_eq (p : Pattern4 m t D) (π : Fin t → Fin (m-1)) {z : Pair m} (hz : Small z) :
    p.carrier π z = (p.S z.1).image π ∪ (p.S z.2).image π := by
  simp [carrier,hz,image_union]

theorem narrow_of_defect (p : Pattern4 m t D) (π : Fin t → Fin (m-1))
    (hπ : ∀ U : Finset (Fin t), U.card ≤ (U.image π).card + (D-4))
    {C : Finset (Pair m)} (h : Chain C) (hs : ∀ z ∈ C, Small z)
    (hd : (C.biUnion (p.carrier π)).card < C.card) :
    ∃ y, Small y ∧ p.Narrow y ∧ ∀ z ∈ C, z ≤ y := by
  obtain ⟨y,hy,hu,hc⟩ := h.maximum hs (card_pos.mp (by omega))
  refine ⟨y,hs _ hy,?_,hu⟩
  have hb := card_le_card (subset_biUnion_of_mem (p.carrier π) hy)
  rw [p.carrier_eq π (hs _ hy),← image_union] at hb
  have hl := hπ (p.S y.1 ∪ p.S y.2)
  unfold Narrow
  unfold degree at hc
  omega

/-- Independent vectors supported on a finite set of coordinates
cannot outnumber those coordinates. -/
theorem size_of_independent {ι κ : Type} [DecidableEq κ]
    (s : ι → Finset κ) (V : ι → κ → ℝ) (C : Finset ι)
    (hz : ∀ z c, c ∉ s z → V z c = 0)
    (hi : LinearIndependent ℝ (fun z : ↥C => V z.val)) :
    C.card ≤ (C.biUnion s).card := by
  let Y := C.biUnion s
  let W := fun (z : ↥C) (i : ↥Y) => V z.val i.val
  have hw : LinearIndependent ℝ W := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h
    apply Fintype.linearIndependent_iff.mp hi g
    funext c
    rw [Finset.sum_apply]
    by_cases hc : c ∈ Y
    · have he := congrFun h (⟨c,hc⟩ : ↥Y)
      rw [Finset.sum_apply] at he
      exact he
    · exact sum_eq_zero fun z _ => by
        rw [Pi.smul_apply,hz _ c (fun he => hc (mem_biUnion.mpr ⟨z.val,z.property,he⟩)),smul_zero]
  have hb := hw.fintype_card_le_finrank
  rwa [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at hb

end K5.Pattern4
