import K5.Tucker
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform separation from zero for the finite complex of chains
of signed pairs. -/

namespace K5.Balance

open Finset

abbrev Face (m : ℕ) := Finset (Fin m) × Finset (Fin m)

variable {m d : ℕ}

def Good (p : Face m) := Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).Nonempty

def weights (m : ℕ) : Set (Face m → ℝ) :=
  Set.Icc 0 1 ∩
    {w | (∑ p, w p) = 1} ∩
    {w | ∀ p, ¬ Good p → w p = 0} ∩
    {w | ∀ p q, ¬ (p ≤ q ∨ q ≤ p) → w p * w q = 0}

theorem weights_compact (m : ℕ) : IsCompact (weights m) := by
  unfold weights
  refine ((isCompact_Icc.inter_right ?_).inter_right ?_).inter_right ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
    exact isClosed_eq (continuous_apply p) continuous_const
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ => ?_
    exact isClosed_eq ((continuous_apply p).mul (continuous_apply q)) continuous_const

def Balanced (V : Face m → Fin d → ℝ) : Prop :=
  ∃ (C : Finset (Face m)) (w : Face m → ℝ),
    (∀ p ∈ C, Good p) ∧ (∀ p ∈ C, ∀ q ∈ C, p ≤ q ∨ q ≤ p) ∧
    (∀ p ∈ C, 0 < w p) ∧ (∑ p ∈ C, w p) = 1 ∧
    (∀ i, ∑ p ∈ C, w p * V p i = 0)

noncomputable def value (V : Face m → Fin d → ℝ) (w : Face m → ℝ) : Fin d → ℝ :=
  fun i => ∑ p, w p * V p i

theorem uniform (V : Face m → Fin d → ℝ) (h : ¬ Balanced V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ weights m, ε ≤ ‖value V w‖ := by
  have hc : Continuous (value V) := by
    unfold value
    exact continuous_pi fun i => by fun_prop
  refine (weights_compact m).exists_forall_le' (f := fun w => ‖value V w‖)
    hc.norm.continuousOn ?_
  rintro w ⟨⟨⟨⟨hn,_⟩,hs⟩,hg⟩,hc⟩
  apply norm_pos_iff.mpr
  intro he
  apply h
  let C := univ.filter fun p => w p ≠ 0
  have hp {p} (h : p ∈ C) : w p ≠ 0 := (mem_filter.mp h).2
  have hz {p} (h : p ∉ C) : w p = 0 := by simpa [C] using h
  refine ⟨C,w,?_,?_,?_,?_,?_⟩
  · exact fun p hp' => by_contra fun bad => hp hp' (hg p bad)
  · intro p hp' q hq
    by_contra bad
    exact (mul_ne_zero (hp hp') (hp hq)) (hc p q bad)
  · exact fun p hp' => lt_of_le_of_ne (hn p) (hp hp').symm
  · exact (sum_subset (subset_univ C) (fun p _ h => hz h)).trans hs
  · intro i
    rw [sum_subset (subset_univ C) (fun p _ h => by rw [hz h,zero_mul])]
    exact congrFun he i

variable {N : ℕ}

noncomputable def hist (N : ℕ) (f : ℕ → Face m) (p : Face m) : ℝ :=
  ∑ j ∈ range N, if f j = p then (N : ℝ)⁻¹ else 0

private theorem hist_support (f : ℕ → Face m) (p : Face m) (h : hist N f p ≠ 0) :
    ∃ j ∈ range N, f j = p := by
  by_contra! hh
  exact h (sum_eq_zero fun j hj => ite_eq_right (hh j hj))

theorem hist_weights (hN : 0 < N) (f : ℕ → Face m) (hg : ∀ j ∈ range N, Good (f j))
    (hc : ∀ i ∈ range N, ∀ j ∈ range N, f i ≤ f j ∨ f j ≤ f i) :
    hist N f ∈ weights m := by
  have hp (p) : 0 ≤ hist N f p := sum_nonneg fun i _ => by split <;> positivity
  have h1 : (∑ p, hist N f p) = 1 := by
    unfold hist
    rw [sum_comm]
    simp [hN.ne']
  refine ⟨⟨⟨⟨hp,fun p => (single_le_sum (f := hist N f) (fun x _ => hp x)
    (mem_univ p)).trans h1.le⟩,h1⟩,?_⟩,?_⟩
  · intro p h
    by_contra hn
    obtain ⟨i,hi,rfl⟩ := hist_support f p hn
    exact h (hg i hi)
  · intro p q h
    by_contra hn
    obtain ⟨i,hi,rfl⟩ := hist_support f p (left_ne_zero_of_mul hn)
    obtain ⟨j,hj,rfl⟩ := hist_support f q (right_ne_zero_of_mul hn)
    exact h (hc i hi j hj)

theorem value_hist (N : ℕ) (V : Face m → Fin d → ℝ) (f : ℕ → Face m) (i : Fin d) :
    value V (hist N f) i = (N : ℝ)⁻¹ * ∑ j ∈ range N, V (f j) i := by
  unfold value hist
  simp_rw [sum_mul]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun j _ => by simp [ite_mul]

end K5.Balance
