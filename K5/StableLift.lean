import K5.FourPrefix

/-!
# Lifting finite covering bounds to omission estimates

A stable board has a missing vertex under every permutation. On a
template covering all sufficiently small families of marked vertices,
this gives a local omission count. Uniform averaging suffices at order
twelve. At order thirteen a sparse relabeling must also account for
marks containing a prescribed four-set.
-/

namespace K5.Prefix

open Finset

def Cover (n s : ℕ) (T : ColorFamily n) : Prop :=
  ∀ R ⊆ T, R.card < s → ∃ σ : Equiv.Perm (Fin n),
    ∀ i : ↥(stableBoard n),
      relabel σ (boardVertex i) ∈ T ∧ relabel σ (boardVertex i) ∉ R

def Sparse13 (T : ColorFamily 13) : Prop :=
  ∀ R : ColorFamily 13, R.card ≤ 21 → ∃ σ : Equiv.Perm (Fin 13),
    (T.filter fun A => relabel σ A ∈ R).card < 7

def Sparse13Core (T : ColorFamily 13) : Prop :=
  ∀ J : Finset (Fin 13), J.card = 4 → ∀ R : ColorFamily 13, R.card ≤ 19 →
    ∃ σ : Equiv.Perm (Fin 13),
      (T.filter fun A => relabel σ A ∈ R ∨ J ⊆ (relabel σ A).val).card < 7

theorem Cover.hits {n s : ℕ} {T : ColorFamily n} (h : Cover n s T) (hn : 10 ≤ n)
    (Q : PaletteAssignment n (n-10+1)) (hq : Separated Q) (σ : Equiv.Perm (Fin n)) :
    s ≤ (T.filter fun A => relabel σ A ∈ uncovered Q).card := by
  by_contra! hl
  obtain ⟨τ,hτ⟩ := h _ (filter_subset _ _) hl
  obtain ⟨i,hi⟩ := board_misses hn Q hq (τ.trans σ)
  refine (hτ i).2 (mem_filter.mpr ⟨(hτ i).1,mem_filter.mpr ⟨mem_univ _,?_⟩⟩)
  rwa [relabel_trans]

/-- Ten marked members out of 192 imply at least 42 omissions overall. -/
theorem omissions42_of_cover (h : ∃ T : ColorFamily 12, T.card = 192 ∧ Cover 12 10 T) :
    Omissions 42 := by
  obtain ⟨T,hT,hc⟩ := h
  intro Q hq
  let f := fun A => weightedDemand 1 (fun _ : Fin 12 => 0) A - (Q A).card
  have hit (σ : Equiv.Perm (Fin 12)) : 10 ≤ ∑ i : ↥T, f (relabel σ i.val) := by
    have hi := hc.hits (by decide) Q hq σ
    rw [card_filter] at hi
    rw [sum_coe_sort T (fun A => f (relabel σ A))]
    refine hi.trans (sum_le_sum fun A _ => ?_)
    split
    next h => simp [f,weightedDemand,(mem_filter.mp h).2]
    next => exact Nat.zero_le _
  have hh := average_template (n:=12) (fun i : ↥T => i.val) f 10 hit
  rw [Fintype.card_coe,hT,show Nat.choose 12 5 = 792 by decide] at hh
  change 42 ≤ ∑ A,f A
  omega

private theorem ordinary {T : ColorFamily 13} (hc : Cover 13 7 T) (hs : Sparse13 T)
    (Q : PaletteAssignment 13 4) (hq : Separated Q) :
    22 ≤ shortfall (weightedDemand 1 (fun _ => 0)) Q := by
  rw [show weightedDemand 1 (fun _ : Fin 13 => 0) = (fun _ => 1) by
    funext A; simp [weightedDemand],shortfall_one]
  by_contra! hl
  obtain ⟨σ,hσ⟩ := hs (uncovered Q) (by omega)
  exact hσ.not_ge (hc.hits (by decide) Q hq σ)

theorem ordinary13_of_cover
    (h : ∃ T : ColorFamily 13, T.card = 432 ∧ Cover 13 7 T ∧ Sparse13 T)
    (Q : PaletteAssignment 13 4) (hq : Separated Q) :
    22 ≤ shortfall (weightedDemand 1 (fun _ => 0)) Q := by
  obtain ⟨_,_,hc,hs⟩ := h
  exact ordinary hc hs Q hq

theorem four13_of_cover {T : ColorFamily 13} (hc : Cover 13 7 T)
    (hs : Sparse13 T) (hk : Sparse13Core T) : Four13 := by
  intro Q hq
  refine ⟨ordinary hc hs Q hq,?_⟩
  intro J hJ
  by_contra! hl
  let R := (uncovered Q).filter fun A => ¬ J ⊆ A.val
  have hh : R.card ≤ ∑ A : Vertex 13, (if J ⊆ A.val then 0 else 1 - (Q A).card) := by
    unfold R uncovered
    rw [filter_filter,card_filter]
    refine sum_le_sum fun A _ => ?_
    split
    next h => simp [h.1,h.2]
    next => exact Nat.zero_le _
  obtain ⟨σ,hσ⟩ := hk J hJ R (by omega)
  refine hσ.not_ge ((hc.hits (by decide) Q hq σ).trans (card_le_card ?_))
  intro A ha
  obtain ⟨ha,hq⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha,?_⟩
  by_cases hj : J ⊆ (relabel σ A).val
  · exact Or.inr hj
  · exact Or.inl (mem_filter.mpr ⟨hq,hj⟩)

end K5.Prefix
