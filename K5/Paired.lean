import K5.LocalCriteria
import K5.MatchRate
import K5.ThirteenLift
import K5.StableLift
import K5.RequestLift

/-!
# Three covering checks suffice for the 41-fold reduction

These are assertions solely about small families of subsets and permutations.
The implications below do not assert their premises.
-/

namespace K5.Prefix
open Finset

theorem sparse_both {T : ColorFamily 13} (ht : MatchShape T) :
    Sparse13 T ∧ Sparse13Core T := by
  constructor
  · intro R hr
    obtain ⟨x,y,hxy,h⟩ := pair21 R hr
    obtain ⟨σ,_,hl⟩ := match_rate ht R x y hxy h
    exact ⟨σ,hl⟩
  intro J hj R hr
  obtain ⟨x,hx,y,hy,hxy,h⟩ := pair19 J hj R hr
  obtain ⟨σ,hσ,hl⟩ := match_rate ht R x y hxy h
  refine ⟨σ,lt_of_le_of_lt (card_le_card ?_) hl⟩
  intro A ha
  obtain ⟨ha,hA⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha,hA.resolve_right ?_⟩
  intro hs
  have sub : ({x,y} : Finset (Fin 13)) ⊆ (relabel σ A).val :=
    insert_subset (hs hx) (singleton_subset_iff.mpr (hs hy))
  have he := inter_relabel hσ A
  rw [inter_eq_right.mpr sub,show ({x,y} : Finset (Fin 13)).card = 2 by simp [hxy]] at he
  have hz : (T.filter fun V => (V.val ∩ ends).card = 2).card = 0 := ht ⟨2,by decide⟩
  exact (notMem_empty A) (card_eq_zero.mp hz ▸
    (mem_filter.mpr ⟨ha,he.symm⟩ : A ∈ T.filter fun V => (V.val ∩ ends).card = 2))

end K5.Prefix

namespace K5
open Prefix

structure CoverChecks : Prop where
  stable12 : ∃ T : ColorFamily 12, T.card = 192 ∧ Cover 12 10 T
  marked12 : RequestCover
  stable13 : ∃ T : ColorFamily 13, MatchShape T ∧ Cover 13 7 T

theorem CoverChecks.local_estimates (h : CoverChecks) : LocalEstimates := by
  obtain ⟨T,hT,hc⟩ := h.stable13
  exact ⟨omissions42_of_cover h.stable12,unit12_of_request_cover h.marked12,
    four13_of_cover hc (sparse_both hT).1 (sparse_both hT).2⟩

theorem forty_one_of_covers (h : CoverChecks) :
    LastFamily ↔ ∀ n : ℕ, 13 ≤ n → n ≤ 47 → Exact (n:=n) (fun _ => 41) (9*n-8) :=
  last_iff_41_of_local h.local_estimates

end K5
