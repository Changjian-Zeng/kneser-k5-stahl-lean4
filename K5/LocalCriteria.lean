import K5.PriceCombine
import K5.Gain
import K5.FourPrefix
import K5.Residual

/-!
# Local sufficient conditions for the 41-fold reduction

The three indicated estimates at orders 12 and 13 are explicit premises.
They do not enter the unconditional 46-fold equivalence.
-/

namespace K5
open Prefix Finset
open scoped Classical

structure LocalEstimates : Prop where
  ordinary12 : Omissions 42
  unit12 : Unit12
  ordinary13 : Four13

namespace Limit

theorem thirteen_excluded (h : LocalEstimates) {n t : ℕ}
    (hn : 15 ≤ n) (hu : n ≤ 23) (ht : t = n-9+13)
    (w : PointWeight n) (P : PaletteAssignment n t)
    (hw : (∑ i,w i)=13) (hp : IsWeightedColoring (weightedDemand 1 w) P)
    (hc : Uncentered P) : False := by
  have hz : shortfall (weightedDemand 1 w) P = 0 := by simp [shortfall,hp.1]
  have g : GainBound := fun hn hu G hi x ha => gain_price hn hu G hi x ha
  choose z k hr using fun c => classify g hn hu _ (colorClass_isIntersecting P hp.2 c) (hc c)
  have cap : (∑ c, charge n (k c)) ≤ free n := by
    have hh := sum_le_sum (s:=univ) fun c _ => (hr c).capacity
    rw [sum_add_distrib,sum_add_distrib,total_colorClass_card_eq_total_palette_card,
      sum_const,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at hh
    simp_rw [hp.1] at hh
    rw [weightedDemand_sum_closed, hw, Nat.mul_one] at hh
    subst t
    unfold free
    omega
  have price {m u : ℕ} (hm : m ≤ u) (e : Fin m ↪ Fin n) (c : Fin t) :
      min 126 (costOn P z c e) ≤ pay n u (k c) := by
    by_cases h1 : k c = .core
    · obtain ⟨J,hJ,he⟩ := (hr c).core h1
      rw [h1]
      exact (min_le_right _ _).trans ((costOn_core P z c e hJ he).trans (Nat.sub_le_sub_right hm 4))
    by_cases h2 : k c = .deep
    · rw [h2]; exact min_le_left _ _
    have eq : pay n 12 (k c) = pay n u (k c) := by
      cases he : k c <;> simp [he,pay] at h1 ⊢
    rw [← eq]
    exact (min_le_right _ _).trans ((costOn_le P z c e).trans ((hr c).ordinary h1 h2))
  have h12 : Restricted P z (fun c => pay n 12 (k c)) := fun _ _ hm e c => price hm e c
  have h13 : Restricted13 P z (fun c => pay n 13 (k c)) := fun _ _ hm e c => price hm e c
  have hl : 13 ≤ n := by omega
  refine combine hn hu ht k cap ?_ ?_ ?_ ?_ ?_
  · exact fun H hH => ten_price hl ht hw hp.2 hz H z hH _ h12
  · exact fun H hH hd => eleven_price hl ht hw hp.2 hz H z hH _ h12
      (fun c h' => (hr c).deep (hd c h'))
  · exact fun H hH => twelve_price hl ht hw hp.2 hz H z hH _ h12 h.ordinary12
  · exact fun H hH => four_price hl ht hw hp.2 hz H z hH _ h13 h.unit12 h.ordinary13
  · intro H hH j hj hk
    obtain ⟨J,hJ,hc⟩ := (hr j).core hk
    exact four_core hl ht hw hp.2 hz H z hH _ h13 h.unit12 h.ordinary13 hj hJ hc

end Limit

theorem twelve_reduction (h : LocalEstimates) (ht : ∀ {n d : ℕ}, 13 ≤ n → n ≤ 47 →
    5 ≤ d → d ≤ 12 → ∀ (w : PointWeight n) (P : PaletteAssignment n (n-9+d)),
    (∑ i,w i) = d → IsWeightedColoring (weightedDemand 1 w) P →
    Uncentered P → 5 ≤ (univ.filter fun i : Fin n => w i ≠ 0).card →
    (∀ i, w i + 4 ≤ d) → False) : Full := by
  apply bounded_reduction
  intro n d hn hu hd hd' hm w P hw hp hc hs ha _
  by_cases he : d = 13
  · subst he
    obtain ⟨hl,hr⟩ := range_of_thirteen hn hu hm w P hw hp hc
    exact Limit.thirteen_excluded h hl hr rfl w P hw hp hc
  exact ht hn hu hd (by omega) w P hw hp hc hs ha

theorem forty_one_of_local (h : LocalEstimates) : Full ↔ UniformTests 8 := by
  refine ⟨fun hf => LastFamily.uniform (Full.last hf) 8,?_⟩
  intro ht
  apply twelve_reduction h
  intro n d hn hu _ hd w P hw hp _ _ ha
  have hb (i) : w i ≤ 8 := by have := ha i; omega
  have := from_test (by omega) (ht.test hn hu) w hb P hp.2 (by simp [shortfall,hp.1])
  omega

theorem last_iff_41_of_local (h : LocalEstimates) :
    LastFamily ↔ ∀ n : ℕ, 13 ≤ n → n ≤ 47 → Exact (n:=n) (fun _ => 41) (9*n-8) :=
  full_iff_last.symm.trans (forty_one_of_local h)

end K5
