import K5.PrefixBound
import K5.CorePrice
import K5.CoreOmissions

/-!
# The residual medium color

The only possible large-weight profile has a single medium color.
Its exceptions either share a four-set, where the board bound applies,
or exclude too many incidences through the center.
-/

namespace K5.Prefix

open Finset

private theorem final_cost {n h u v f : ℕ} (hn : 16 ≤ n) (hu : n ≤ 18) (hh : h = n-9+10)
    (h1 : u + h*base n ≤ h*(n-1).choose 4)
    (h2 : v + 3*((n-4).choose 4 - (n-4).choose 2) ≤ 3*(n-1).choose 4)
    (h3 : f + (n-6).choose 4 + 2*(n-7).choose 3 ≤ (n-1).choose 4 + (n-4))
    (h4 : n.choose 5 + (n-1).choose 4*14 ≤ u + f + v) : False := by
  subst h
  have hx : n.choose 5 + (n-1).choose 4*14 + (n-9+10)*base n +
      3*((n-4).choose 4 - (n-4).choose 2) + (n-6).choose 4 + 2*(n-7).choose 3 ≤
      (n-9+10)*(n-1).choose 4 + 3*(n-1).choose 4 + (n-1).choose 4 + (n-4) := by omega
  clear h1 h2 h3 h4
  interval_cases n <;> revert hx <;> decide +kernel

theorem uncentered_bound {n d t : ℕ} {w : PointWeight n} {P : PaletteAssignment n t}
    (hn : 13 ≤ n) (hu : n ≤ 25) (ht : t = n-9+d) (hd : 14 ≤ d)
    (ho : Omissions 23) (hc : CoreHoles)
    (hw : (∑ i,w i) = d) (hp : Separated P)
    (hz : shortfall (weightedDemand 1 w) P = 0)
    (hu' : ∀ c x, 1 ≤ ((colorClass P c).filter fun A => x ∉ A.val).card) : False := by
  refine uncentered hn hu ht hd ho ?_ hw hp hz hu'
  intro h16 h18 h14 z hmin H j hcard hl hj hj3 hjn h1
  rw [h14] at hw ht
  rcases core_price (by omega) (by omega) _ (colorClass_isIntersecting P hp j) (z j) hjn hj3
    with ⟨J,hJ,hcore⟩ | hgap
  · exact core_contradiction hc h16 h18 ht hw hp hz H z hcard hj hjn h1 hJ hcore
  let f := fun c => (colorClass P c).card
  have hfirst : (∑ c ∈ H.erase j,f c) + (H.erase j).card*base n ≤
      (H.erase j).card*(n-1).choose 4 := by
    have hb (c : Fin t) : f c + base n ≤ (n-1).choose 4 := by
      have hm := hm_bound (by omega) _ (colorClass_isIntersecting P hp c) (hu' c)
      have h4 : 1 ≤ (n-6).choose 4 := Nat.choose_pos (by omega)
      unfold f base
      omega
    have h := sum_le_sum (s:=H.erase j) fun c _ => hb c
    rwa [sum_add_distrib,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at h
  have hlast : (∑ c ∈ Hᶜ,f c) + 3*((n-4).choose 4 - (n-4).choose 2) ≤ 3*(n-1).choose 4 := by
    have hb (c : Fin t) (h : c ∈ Hᶜ) : f c + ((n-4).choose 4 - (n-4).choose 2) ≤
        (n-1).choose 4 :=
      deep_loss hn (by omega) _ (colorClass_isIntersecting P hp c)
        (fun i => (hl c (mem_compl.mp h)).trans_le (hmin c i))
    have h := sum_le_sum hb
    rwa [sum_add_distrib,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,card_compl,
      Fintype.card_fin,show t-H.card=3 by omega] at h
  refine final_cost h16 h18 (by rw [card_erase_of_mem hj]; omega) hfirst hlast hgap ?_
  change _ ≤ (∑ c ∈ H.erase j, f c) + f j + ∑ c ∈ Hᶜ, f c
  rw [sum_erase_add H f hj,sum_add_sum_compl,← Nat.mul_one (n.choose 5),← hw,
    ← weightedDemand_sum_closed]
  unfold f
  rw [total_colorClass_card_eq_total_palette_card]
  refine sum_le_sum fun A _ => ?_
  exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero
    ((single_le_sum (f := fun B => weightedDemand 1 w B - (P B).card)
      (fun _ _ => Nat.zero_le _) (mem_univ A)).trans hz.le))

/-- In a first failure at orders thirteen through twenty-five, total
point weight is at most thirteen. -/
theorem large_exclusion {n d : ℕ} (hn : 13 ≤ n) (hu : n ≤ 25) (hd : 14 ≤ d)
    (w : PointWeight n) (P : PaletteAssignment n (n-9+d)) (hw : (∑ i,w i) = d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (hc : ∀ c x, 1 ≤ ((colorClass P c).filter fun A => x ∉ A.val).card) : False :=
  uncentered_bound hn hu rfl hd omissions23 core_omissions hw hp hz hc

end K5.Prefix
