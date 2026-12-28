import K5.MatchBase
import K5.Slice

namespace K5.Prefix
open Finset

def rate : ℕ → ℕ
  | 0 => 8
  | 1 => 16
  | _ => 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem layers : ∀ j : Fin 3, 33 * (if j.val = 0 then 112 else if j.val = 1 then 320 else 0) =
    rate j * (((univ : Finset (Fin 13)).powersetCard 5).filter fun A =>
      (A ∩ ends).card = j.val).card := by decide +kernel

theorem MatchShape.valid {T : ColorFamily 13} (ht : MatchShape T) (j : Fin 3) :
    33 * (T.filter fun A => (A.val ∩ ends).card = j.val).card =
    rate j * ((univ : ColorFamily 13).filter fun A => (A.val ∩ ends).card = j.val).card := by
  rw [ht j,layers j]
  apply congrArg (rate j * ·)
  symm
  refine card_bij (fun i _ => i.val) (fun i hi => mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,i.property⟩,(mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_
  intro A hA
  obtain ⟨ha,hj⟩ := mem_filter.mp hA
  exact ⟨⟨A,(mem_powersetCard.mp ha).2⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

private theorem bill (R : ColorFamily 13) (x y : Fin 13) (hne : x ≠ y) :
    (∑ A : Vertex 13, rate (A.val ∩ {x,y}).card * (if A ∈ R then 1 else 0)) +
      8*3*codeg R x y = 8*(R.card + deg R x + deg R y) := by
  have hv (A : Vertex 13) : rate (A.val ∩ {x,y}).card +
      8*3*(if x ∈ A.val ∧ y ∈ A.val then 1 else 0) =
      8*(1 + (if x ∈ A.val then 1 else 0) + (if y ∈ A.val then 1 else 0)) := by
    rw [inter_comm,← filter_mem_eq_inter]
    by_cases hx : x ∈ A.val <;> by_cases hy : y ∈ A.val <;>
      simp [hx,hy,hne,rate,filter_insert,filter_singleton]
  have hh := sum_congr (s₁:=R) rfl (fun A _ => hv A)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,
    sum_const,Nat.nsmul_eq_mul,mul_one] at hh
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  unfold deg codeg
  simp only [card_filter]
  exact hh

theorem match_rate {T : ColorFamily 13} (ht : MatchShape T)
    (R : ColorFamily 13) (x y : Fin 13) (hne : x ≠ y)
    (h : 8*(R.card + deg R x + deg R y) < 231 + 8*3*codeg R x y) :
    ∃ σ ∈ tperm ends {x,y}, (T.filter fun A => relabel σ A ∈ R).card < 7 := by
  by_contra! hl
  have hs : ({x,y} : Finset (Fin 13)).card = 2 := by simp [hne]
  have hb : ends.card = 2 := by decide
  have he := slice_estimate T id ends {x,y} hb hs 33 7 rate ht.valid
    (fun A => if A ∈ R then 1 else 0)
    (fun σ hσ => by simpa only [id_eq,card_filter] using hl σ hσ)
  have := bill R x y hne
  omega

end K5.Prefix
