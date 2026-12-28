import K5.RequestSound
import K5.RequestTree

/-!
# A local obstruction on 39 vertices

Twenty-one light vertices have a request of one, and eighteen heavy
vertices contain the weighted point 0. The heavy requests exclude
rainbow triples among their neighbours.
-/

namespace K5
open Finset

namespace Request

def light : ℕ → Vertex 12
  | 0 => ⟨{1,3,5,7,9},by decide⟩
  | 1 => ⟨{1,3,5,7,10},by decide⟩
  | 2 => ⟨{1,3,5,8,10},by decide⟩
  | 3 => ⟨{1,3,6,8,10},by decide⟩
  | 4 => ⟨{1,4,6,8,10},by decide⟩
  | 5 => ⟨{2,4,6,8,10},by decide⟩
  | 6 => ⟨{1,3,5,7,11},by decide⟩
  | 7 => ⟨{1,3,5,8,11},by decide⟩
  | 8 => ⟨{1,3,6,8,11},by decide⟩
  | 9 => ⟨{1,4,6,8,11},by decide⟩
  | 10 => ⟨{2,4,6,8,11},by decide⟩
  | 11 => ⟨{1,3,5,9,11},by decide⟩
  | 12 => ⟨{1,3,6,9,11},by decide⟩
  | 13 => ⟨{1,4,6,9,11},by decide⟩
  | 14 => ⟨{2,4,6,9,11},by decide⟩
  | 15 => ⟨{1,3,7,9,11},by decide⟩
  | 16 => ⟨{1,4,7,9,11},by decide⟩
  | 17 => ⟨{2,4,7,9,11},by decide⟩
  | 18 => ⟨{1,5,7,9,11},by decide⟩
  | 19 => ⟨{2,5,7,9,11},by decide⟩
  | _ => ⟨{3,5,7,9,11},by decide⟩

def heavy : ℕ → Vertex 12
  | 0 => ⟨{0,2,4,6,8},by decide⟩
  | 1 => ⟨{0,2,4,6,9},by decide⟩
  | 2 => ⟨{0,2,4,7,9},by decide⟩
  | 3 => ⟨{0,2,5,7,9},by decide⟩
  | 4 => ⟨{0,3,5,7,9},by decide⟩
  | 5 => ⟨{0,2,4,6,10},by decide⟩
  | 6 => ⟨{0,2,4,7,10},by decide⟩
  | 7 => ⟨{0,2,5,7,10},by decide⟩
  | 8 => ⟨{0,3,5,7,10},by decide⟩
  | 9 => ⟨{0,2,4,8,10},by decide⟩
  | 10 => ⟨{0,2,5,8,10},by decide⟩
  | 11 => ⟨{0,3,5,8,10},by decide⟩
  | 12 => ⟨{0,2,6,8,10},by decide⟩
  | 13 => ⟨{0,3,6,8,10},by decide⟩
  | 14 => ⟨{0,4,6,8,10},by decide⟩
  | 15 => ⟨{0,2,4,9,11},by decide⟩
  | 16 => ⟨{0,2,7,9,11},by decide⟩
  | _ => ⟨{0,5,7,9,11},by decide⟩

private theorem pairs :
    ∀ i j : Fin 32, initial.testBit (slot i j) = false ∧
      (initial.testBit (slot i j + 1) = true →
        Disjoint (light i).val (light j).val) := by decide +kernel

private theorem avoidance :
    ∀ i : Fin 32, ∀ r : Fin 18, avoids i r = true →
      Disjoint (light i).val (heavy r).val := by decide +kernel

private theorem avoidance_all {i r : ℕ} (hi : i < 32) (h : avoids i r = true) :
    KneserAdj (light i) (heavy r) :=
  avoidance ⟨i,hi⟩ ⟨r,of_decide_eq_true (Bool.and_eq_true_iff.mp h).1⟩ h

private theorem zero_heavy : ∀ r : Fin 18, (0 : Fin 12) ∈ (heavy r).val := by decide +kernel

end Request

open Request

def V0 : Finset (Vertex 12) := (range 21).image light ∪ (range 18).image heavy

theorem V0_card : V0.card = 39 := by decide +kernel

private theorem light_mem : ∀ i : Fin 32, light i ∈ V0 := by decide +kernel

private theorem no_rainbow {S : Finset (Fin 4)} (hs : 2 ≤ S.card)
    {a b c : Fin 4} (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S)
    (hac : a ≠ c) (hbc : b ≠ c) : a = b := by
  by_contra hab
  have hsub : ({a,b,c} : Finset (Fin 4)) ⊆ Sᶜ := by
    simp [insert_subset_iff,singleton_subset_iff,ha,hb,hc]
  have h := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hab,hac]),card_pair hbc,card_compl,Fintype.card_fin] at h
  omega

theorem request_obstruction (P : PaletteAssignment 12 4) (hp : Separated P) :
    ∃ A ∈ V0, (P A).card < weightedDemand 1 (fun i => if i = 0 then 1 else 0) A := by
  by_contra! h
  have hchoices (i : ℕ) : ∃ c : Fin 4, i < 32 → c ∈ P (light i) := by
    by_cases hi : i < 32
    · have hcard : 1 ≤ (P (light i)).card :=
        (weightedDemand_ge_base _ _ _).trans (h _ (light_mem ⟨i,hi⟩))
      obtain ⟨c,hc⟩ := card_pos.mp hcard
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun ha => (hi ha).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hchoices
  have hinit : Holds f initial := by
    intro i j hi hj
    obtain ⟨u,v⟩ := pairs ⟨i,hi⟩ ⟨j,hj⟩
    constructor
    · intro he
      exact (Bool.false_ne_true (u.symm.trans he)).elim
    · intro he heq
      exact disjoint_left.mp (hp (v he)) (hf i hi) (heq.symm ▸ hf j hj)
  refine check_sound ?_ hinit certificate verified
  intro i j k r hi hj hk ha hb hc
  have hr : r < 18 := of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
  have hR : 2 ≤ (P (heavy r)).card := by
    have hu : heavy r ∈ V0 := mem_union_right _ (mem_image.mpr ⟨r,mem_range.mpr hr,rfl⟩)
    have hz : (0 : Fin 12) ∈ (heavy r).val := zero_heavy ⟨r,hr⟩
    simpa [weightedDemand,hz] using h (heavy r) hu
  exact no_rainbow hR
    (disjoint_left.mp (hp (avoidance_all hi ha)) (hf i hi))
    (disjoint_left.mp (hp (avoidance_all hj hb)) (hf j hj))
    (disjoint_left.mp (hp (avoidance_all hk hc)) (hf k hk))

end K5
