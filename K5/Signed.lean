import K5.Generic

/-!
# Signed vectors, opposite labels and independent representatives

Small perturbations of representative coordinates are made simultaneously
with their negatives at the opposite labels. Each tested subfamily contains
at most one element of a nontrivial orbit, so the selected minor still has
a diagonal perturbation. Zero coordinates are preserved exactly.
-/

namespace K5

open Filter Topology

variable {ι κ : Type}

/-- A supported family with the indicated weak signs. -/
def WeakSign (s pos : ι → Finset κ) (v : ι → κ → ℝ) : Prop :=
  (∀ i c, c ∉ s i → v i c = 0) ∧
  (∀ i c, c ∈ s i → c ∈ pos i → 0 ≤ v i c) ∧
  (∀ i c, c ∈ s i → c ∉ pos i → v i c ≤ 0)

/-- The exact support and the sign on each of its coordinates. -/
def StrictSign (s pos : ι → Finset κ) (v : ι → κ → ℝ) : Prop :=
  (∀ i c, c ∉ s i → v i c = 0) ∧
  (∀ i c, c ∈ s i → c ∈ pos i → 0 < v i c) ∧
  (∀ i c, c ∈ s i → c ∉ pos i → v i c < 0)

namespace Signed

private def Allowed (s : ι → Finset κ) (flip : ι → ι) (v : ι → κ → ℝ) : Prop :=
  (∀ i c, c ∉ s i → v i c = 0) ∧ (∀ i, flip i ≠ i → v (flip i) = -v i)

private theorem Allowed.step {s : ι → Finset κ} {flip : ι → ι} {v w : ι → κ → ℝ}
    (h : Allowed s flip v) (hw : Allowed s flip w) (δ : ℝ) :
    Allowed s flip (v + δ • w) := by
  constructor
  · intro i c hc
    simp [h.1 i c hc,hw.1 i c hc]
  · intro i hi
    simp [h.2 i hi, hw.2 i hi, add_comm]

private theorem direction [DecidableEq κ] (s : ι → Finset κ) (flip : ι → ι)
    (hf : Function.Involutive flip) (hs : ∀ i, s (flip i) = s i)
    (J : Finset ι) (hj : ∀ j ∈ J, flip j ≠ j → flip j ∉ J)
    (f : ↥J ↪ κ) (hr : ∀ j, f j ∈ s j.val) :
    ∃ w : ι → κ → ℝ, Allowed s flip w ∧
      ∀ i j : ↥J, w i.val (f j) = if f i = f j then 1 else 0 := by
  classical
  let b := fun (i : ι) (c : κ) =>
    if hi : i ∈ J then if f ⟨i,hi⟩ = c then (1 : ℝ) else 0 else 0
  let w := fun (i : ι) => if flip i = i then b i else b i - b (flip i)
  have hb (i) (c) (hc : c ∉ s i) : b i c = 0 := by
    unfold b
    split
    · rename_i hi
      exact ite_eq_right (show f ⟨i,hi⟩ ≠ c from fun he => hc (he ▸ hr ⟨i,hi⟩))
    · rfl
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro i c hc
    have hc' : c ∉ s (flip i) := by rwa [hs]
    unfold w
    split <;> simp [hb _ _ hc, hb _ _ hc']
  · intro i hi
    simp [w,hf i,hi,Ne.symm hi]
  · intro i j
    have he : w i.val = b i.val := by
      unfold w
      split
      · rfl
      · rename_i hi
        have hz : b (flip i.val) = 0 := by
          funext c
          simp [b,hj _ i.property hi]
        rw [hz, sub_zero]
    rw [he]
    simp [b]

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
private theorem refineOpen (s : ι → Finset κ) (flip : ι → ι)
    (hf : Function.Involutive flip) (hs : ∀ i, s (flip i) = s i)
    (T : Finset (Finset ι)) (v₀ : ι → κ → ℝ) (h0 : Allowed s flip v₀)
    (U : Set (ι → κ → ℝ)) (hu : IsOpen U) (hv : v₀ ∈ U) :
    ∃ v : ι → κ → ℝ, Allowed s flip v ∧ v ∈ U ∧
      ∀ J ∈ T, (∀ j ∈ J, flip j ≠ j → flip j ∉ J) →
        (∃ f : ↥J ↪ κ, ∀ j, f j ∈ s j.val) → LinearIndependent ℝ (fun j : ↥J => v j.val) := by
  classical
  induction T using Finset.induction_on generalizing v₀ U with
  | empty => exact ⟨v₀,h0,hv,by simp⟩
  | @insert J T _ ih =>
    by_cases h : (∀ j ∈ J, flip j ≠ j → flip j ∉ J) ∧
        ∃ f : ↥J ↪ κ, ∀ j, f j ∈ s j.val
    · obtain ⟨hj,f,hr⟩ := h
      obtain ⟨w,hw,he⟩ := direction s flip hf hs J hj f hr
      obtain ⟨δ,hu',hind⟩ :=
        ((Generic.stays v₀ w U hu hv).and (Generic.independent f v₀ w he)).exists
      let V := {u : ι → κ → ℝ | LinearIndependent ℝ (fun j : ↥J => u j.val)}
      have hopen : IsOpen V := by
        have hct : Continuous (fun u : ι → κ → ℝ => fun j : ↥J => u j.val) :=
          continuous_pi fun j => continuous_apply j.val
        exact isOpen_setOfPred_linearIndependent.preimage hct
      obtain ⟨v,ha,⟨hvu,hvj⟩,ht⟩ := ih _ (h0.step hw δ) _ (hu.inter hopen) ⟨hu',hind⟩
      refine ⟨v,ha,hvu,?_⟩
      intro K hK ho hsys
      rcases Finset.mem_insert.mp hK with rfl | hk
      · exact hvj
      · exact ht K hk ho hsys
    · obtain ⟨v,ha,hvu,ht⟩ := ih v₀ h0 U hu hv
      refine ⟨v,ha,hvu,?_⟩
      intro K hK ho hsys
      rcases Finset.mem_insert.mp hK with rfl | hk
      · exact (h ⟨ho,hsys⟩).elim
      · exact ht K hk ho hsys

private theorem select (s pos : ι → Finset κ) (flip : ι → ι)
    (hf : Function.Involutive flip) (hs : ∀ i, s (flip i) = s i)
    (hp : ∀ i, flip i ≠ i → ∀ c, c ∈ s i → (c ∈ pos (flip i) ↔ c ∉ pos i))
    (v₀ : ι → κ → ℝ) (h0 : WeakSign s pos v₀)
    (hodd : ∀ i, flip i ≠ i → v₀ (flip i) = -v₀ i)
    (U : Set (ι → κ → ℝ)) (hu : IsOpen U) (hv : v₀ ∈ U) :
    ∃ v : ι → κ → ℝ, StrictSign s pos v ∧ (∀ i, flip i ≠ i → v (flip i) = -v i) ∧
      v ∈ U ∧ ∀ J : Finset ι, (∀ j ∈ J, flip j ≠ j → flip j ∉ J) →
        (∃ f : ↥J ↪ κ, ∀ j, f j ∈ s j.val) → LinearIndependent ℝ (fun j : ↥J => v j.val) := by
  classical
  let b := fun i c => if c ∈ s i then if c ∈ pos i then (1:ℝ) else -1 else 0
  have hb : Allowed s flip b := by
    refine ⟨fun i c hc => by simp [b,hc],?_⟩
    intro i hi
    funext c
    by_cases hc : c ∈ s i
    · by_cases hp' : c ∈ pos i <;> simp [b,hs i,hc,hp i hi c hc,hp']
    · simp [b,hs i,hc]
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδu⟩ := (hpos.and (Generic.stays v₀ b U hu hv)).exists
  let V := {v : ι → κ → ℝ | ∀ i c, c ∈ s i → c ∈ pos i → 0 < v i c}
  let W := {v : ι → κ → ℝ | ∀ i c, c ∈ s i → c ∉ pos i → v i c < 0}
  have hoV : IsOpen V := by
    simp only [V, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun c =>
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt continuous_const ((continuous_apply c).comp (continuous_apply i))
  have hoW : IsOpen W := by
    simp only [W, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun c =>
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt ((continuous_apply c).comp (continuous_apply i)) continuous_const
  have hmV : v₀ + δ • b ∈ V := by
    intro i c hc hp'
    simpa [b,hc,hp'] using add_pos_of_nonneg_of_pos (h0.2.1 i c hc hp') hδ
  have hmW : v₀ + δ • b ∈ W := by
    intro i c hc hp'
    simpa [b,hc,hp'] using add_neg_of_nonpos_of_neg (h0.2.2 i c hc hp') (neg_neg_of_pos hδ)
  have hallow : Allowed s flip v₀ := ⟨h0.1,hodd⟩
  obtain ⟨v,ha,⟨hvu,hvV,hvW⟩,ht⟩ := refineOpen s flip hf hs Finset.univ _
    (hallow.step hb δ) _ (hu.inter (hoV.inter hoW)) ⟨hδu,hmV,hmW⟩
  exact ⟨v,⟨ha.1,hvV,hvW⟩,ha.2,hvu,fun J => ht J (Finset.mem_univ _)⟩

end Signed

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Generic vectors with arbitrary prescribed signs. -/
theorem signed_open (s pos : ι → Finset κ)
    (v₀ : ι → κ → ℝ) (h0 : WeakSign s pos v₀)
    (U : Set (ι → κ → ℝ)) (hu : IsOpen U) (hv : v₀ ∈ U) :
    ∃ v : ι → κ → ℝ, StrictSign s pos v ∧ v ∈ U ∧
      ∀ J : Finset ι, (∃ f : ↥J ↪ κ, ∀ j, f j ∈ s j.val) →
        LinearIndependent ℝ (fun j : ↥J => v j.val) := by
  obtain ⟨v,hv',_,hvu,ht⟩ := Signed.select s pos id (fun _ => rfl) (fun _ => rfl)
    (fun _ h => (h rfl).elim) v₀ h0 (fun _ h => (h rfl).elim) U hu hv
  exact ⟨v,hv',hvu,fun J => ht J (fun _ _ h => (h rfl).elim)⟩

/-- Generic signed vectors with an oddness constraint. Independence
is asserted only on subfamilies containing no opposite pair. -/
theorem odd_signed_open (s pos : ι → Finset κ) (flip : ι → ι)
    (hf : Function.Involutive flip) (hs : ∀ i, s (flip i) = s i)
    (hp : ∀ i c, c ∈ s i → (c ∈ pos (flip i) ↔ c ∉ pos i))
    (v₀ : ι → κ → ℝ) (h0 : WeakSign s pos v₀)
    (hodd : ∀ i, v₀ (flip i) = -v₀ i)
    (U : Set (ι → κ → ℝ)) (hu : IsOpen U) (hv : v₀ ∈ U) :
    ∃ v : ι → κ → ℝ, StrictSign s pos v ∧ (∀ i, v (flip i) = -v i) ∧ v ∈ U ∧
      ∀ J : Finset ι, (∀ j ∈ J, flip j ∉ J) →
        (∃ f : ↥J ↪ κ, ∀ j, f j ∈ s j.val) → LinearIndependent ℝ (fun j : ↥J => v j.val) := by
  obtain ⟨v,hv',ho,hvu,ht⟩ := Signed.select s pos flip hf hs
    (fun i _ => hp i) v₀ h0 (fun i _ => hodd i) U hu hv
  refine ⟨v,hv',?_,hvu,fun J h => ht J (fun i hi _ => h i hi)⟩
  intro i
  by_cases hi : flip i = i
  · rw [hi]
    funext c
    have hc : c ∉ s i := by
      intro h
      have h' := hp i c h
      rw [hi] at h'
      exact iff_not_self h'
    simp [hv'.1 i c hc]
  · exact ho _ hi

end K5

