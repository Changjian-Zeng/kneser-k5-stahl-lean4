import K5.OrbitCore

/-! # Density estimates for arbitrary templates relative to a block -/

namespace K5
open Finset

theorem slice_estimate {n s : ℕ} {ι : Type} (E : Finset ι) (v : ι → Vertex n)
    (B S : Finset (Fin n)) (hb : B.card = s) (hs : S.card = s)
    (a b : ℕ) (p : ℕ → ℕ)
    (valid : ∀ j : Fin (s+1), a * (E.filter fun i => ((v i).val ∩ B).card = j.val).card =
      p j * ((univ : ColorFamily n).filter fun A => (A.val ∩ B).card = j.val).card)
    (f : Vertex n → ℕ)
    (hit : ∀ σ ∈ tperm B S, b ≤ ∑ i ∈ E, f (relabel σ (v i))) :
    a*b ≤ ∑ A : Vertex n, p (A.val ∩ S).card * f A := by
  let T := tperm B S
  let g := fun A => ∑ σ ∈ T, f (relabel σ A)
  have uniform : ∀ j, ∃ c, ∀ A : Vertex n, (A.val ∩ B).card = j → g A = c := by
    intro j
    by_cases h : ∃ A : Vertex n, (A.val ∩ B).card = j
    · obtain ⟨A,ha⟩ := h
      exact ⟨g A,fun C hc => core_uniform B S f C A (hc.trans ha.symm)⟩
    exact ⟨0,fun A ha => (h ⟨A,ha⟩).elim⟩
  have hh : a * (∑ i ∈ E, g (v i)) =
      ∑ A : Vertex n, p (A.val ∩ B).card * g A := by
    have hr (A : Finset (Fin n)) : (A ∩ B).card ∈ range (s+1) :=
      mem_range.mpr (by have : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right; omega)
    rw [← sum_fiberwise_of_maps_to (t:=range (s+1))
          (g:=fun i : ι => ((v i).val ∩ B).card) (fun i _ => hr (v i).val),
        ← sum_fiberwise_of_maps_to (t:=range (s+1))
          (g:=fun A : Vertex n => (A.val ∩ B).card) (fun A _ => hr A.val), mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨c,hc⟩ := uniform j
    have val : a * (E.filter fun i => ((v i).val ∩ B).card = j).card = p j * ((univ : ColorFamily n).filter fun A => (A.val ∩ B).card = j).card :=
      valid ⟨j,mem_range.mp hj⟩
    rw [sum_congr (s₁:=(E.filter fun i => ((v i).val ∩ B).card = j)) (g:=fun _ => c) rfl (fun i hi => hc (v i) (mem_filter.mp hi).2),
      sum_congr (s₁:=((univ : Finset (Vertex n)).filter fun i => (i.val ∩ B).card = j)) (f:=fun A => p (A.val ∩ B).card * g A) (g:=fun _ => p j * c) rfl (fun A ha => by
        rw [hc A (mem_filter.mp ha).2,(mem_filter.mp ha).2]),
      sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
      ← mul_assoc,val,mul_comm (p j),mul_assoc]
  apply Nat.le_of_mul_le_mul_left (c:=T.card) _ (tperm_pos hb hs)
  calc
    _ = a * ∑ _σ ∈ T, b := by rw [sum_const,Nat.nsmul_eq_mul,mul_left_comm]
    _ ≤ a * ∑ σ ∈ T, ∑ i ∈ E, f (relabel σ (v i)) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun σ hσ => hit σ hσ)
    _ = ∑ A : Vertex n, p (A.val ∩ B).card * g A := by rw [sum_comm]; exact hh
    _ = ∑ σ ∈ T, ∑ A : Vertex n, p (A.val ∩ B).card * f (relabel σ A) := by
      unfold g
      simp_rw [mul_sum]
      rw [sum_comm]
    _ = ∑ _σ ∈ T, ∑ A : Vertex n, p (A.val ∩ S).card * f A := by
      refine sum_congr rfl ?_
      intro σ hσ
      rw [← Equiv.sum_comp (relabelEquiv σ) (fun A => p (A.val ∩ S).card * f A)]
      exact sum_congr rfl fun A _ => by simp only [relabelEquiv,Equiv.coe_fn_mk,inter_relabel hσ]
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]

end K5


