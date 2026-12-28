import K5.CarrierBase

/-! The projection does not identify any actual color with another
color. Thus positive weights in a balanced chain cannot occur on a
pair containing a five-set. -/

namespace K5.Pattern4

open Finset
noncomputable section

variable {m t D : ℕ}
variable (p : Pattern4 m t D) (π : Fin t → Fin (m-1)) (H : Pair m → Fin (m-1) → ℝ)

private def actualVec (X : Finset (Fin m)) (c : Fin (m-1)) : ℝ :=
  if c ∈ (p.actual X).image π then 1 else 0

private def extension (z : Pair m) : Fin (m-1) → ℝ := by
  classical
  exact if Small z then H z else p.actualVec π z.1 - p.actualVec π z.2

private theorem ext_odd (ho : ∀ z, Small z → H z.swap = -H z) (z : Pair m) :
    p.extension π H z.swap = -p.extension π H z := by
  classical
  by_cases hz : Small z
  · simp [extension,small_swap,hz,ho _ hz]
  · simp [extension,small_swap,hz]

private theorem ext_nonnegative
    (hp : ∀ z, Small z → ∀ c, c ∉ (p.S z.2).image π → 0 ≤ H z c)
    (z : Pair m) (c : Fin (m-1)) (hc : c ∉ (p.S z.2).image π) :
    0 ≤ p.extension π H z c := by
  classical
  by_cases hz : Small z
  · simpa [extension,hz] using hp z hz c hc
  · have hna : c ∉ (p.actual z.2).image π := fun h => hc (image_mono π p.actual_sub h)
    simp only [extension,hz,↓reduceIte,Pi.sub_apply,actualVec,hna,sub_zero]
    split <;> simp

private theorem ext_positive (z : Pair m) (hz : 5 ≤ z.1.card)
    (c : Fin (m-1)) (hc : c ∈ (p.actual z.1).image π)
    (hd : c ∉ (p.S z.2).image π) :
    0 < p.extension π H z c := by
  have hs : ¬ Small z := fun h => Nat.not_lt.mpr h.2.2.1 hz
  have hna : c ∉ (p.actual z.2).image π := fun h => hd (image_mono π p.actual_sub h)
  simp [extension,hs,actualVec,hna,hc]

private theorem bound_side
    (ha : ∀ X c, c ∈ p.actual X → ∀ z, π z = π c → z = c)
    (hp : ∀ z, Small z → ∀ c, c ∉ (p.S z.2).image π → 0 ≤ H z c)
    {C : Finset (Pair m)} {w : Pair m → ℝ}
    (hw : ∀ z ∈ C, 0 < w z)
    (f : Pair m → Pair m) (hc : ∀ z ∈ C, ∀ y ∈ C, Disjoint (f z).1 (f y).2)
    (hb : ∀ i, ∑ z ∈ C, w z * p.extension π H (f z) i = 0)
    (z : Pair m) (hz : z ∈ C) : (f z).1.card ≤ 4 := by
  by_contra! hl
  obtain ⟨c,hc'⟩ := p.actual_pos hl
  have hnot (y : Pair m) (hy : y ∈ C) : π c ∉ (p.S (f y).2).image π := by
    intro h
    obtain ⟨a,ha',he⟩ := mem_image.mp h
    exact disjoint_left.mp (p.sep (hc z hz y hy)) hc' ((ha _ c hc' a he) ▸ ha')
  have hn (y : Pair m) (hy : y ∈ C) : 0 ≤ w y * p.extension π H (f y) (π c) :=
    mul_nonneg (hw y hy).le (p.ext_nonnegative π H hp _ _ (hnot y hy))
  have hpos := mul_pos (hw z hz)
    (p.ext_positive π H (f z) hl (π c) (mem_image_of_mem _ hc') (hnot z hz))
  exact (ne_of_gt (sum_pos' hn ⟨z,hz,hpos⟩)) (hb (π c))

theorem balance_small (hm : 6 ≤ m)
    (ha : ∀ X c, c ∈ p.actual X → ∀ z, π z = π c → z = c)
    (ho : ∀ z, Small z → H z.swap = -H z)
    (hp : ∀ z, Small z → ∀ c, c ∉ (p.S z.2).image π → 0 ≤ H z c) :
    ∃ (C : Finset (Pair m)) (w : Pair m → ℝ), C.Nonempty ∧ (∀ z ∈ C, Small z) ∧
      Chain C ∧ (∀ z ∈ C, 0 < w z) ∧ ∑ z ∈ C, w z • H z = 0 := by
  let V := fun X Y => p.extension π H (X,Y)
  have hodd (X Y : Finset (Fin m)) (_ : Disjoint X Y) (_ : (X ∪ Y).Nonempty)
      (i : Fin (m-1)) : V Y X i = -V X Y i :=
    congrFun (p.ext_odd π H ho (X,Y)) i
  obtain ⟨C,w,hg,hc,hw,hs,hb⟩ := tucker_balance (m:=m) (by omega)
    (by rw [Fintype.card_fin];omega) V hodd
  have cross (z : Pair m) (hz : z ∈ C) (y : Pair m) (hy : y ∈ C) : Disjoint z.1 y.2 := by
    rcases hc _ hz _ hy with h | h
    · exact (hg _ hy).1.mono_left h.1
    · exact (hg _ hz).1.mono_right h.2
  have hsmall (z : Pair m) (hz : z ∈ C) : Small z := by
    refine ⟨(hg _ hz).1,(hg _ hz).2,p.bound_side π H ha hp hw id cross hb z hz,?_⟩
    refine p.bound_side π H ha hp hw Prod.swap (fun x hx y hy => (cross y hy x hx).symm) ?_ z hz
    intro i
    simp_rw [p.ext_odd π H ho,Pi.neg_apply,mul_neg,sum_neg_distrib]
    exact neg_eq_zero.mpr (hb i)
  have hn : C.Nonempty := by
    by_contra! h
    simp [h] at hs
  refine ⟨C,w,hn,hsmall,hc,hw,?_⟩
  funext i
  rw [Finset.sum_apply]
  refine (sum_congr rfl (g := fun z => w z * V z.1 z.2 i) ?_).trans (hb i)
  intro z hz
  simp [V,extension,hsmall z hz]

end
end K5.Pattern4
