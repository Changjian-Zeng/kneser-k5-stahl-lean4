import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Simultaneous independence with prescribed positive supports

For one subfamily with distinct representatives we perturb the selected
square submatrix by a small positive scalar multiple of the identity.
Only finitely many scalars fail, since a square matrix has finite spectrum.
Openness of independence then allows induction over all subfamilies.
-/

namespace K5

open Filter Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

namespace Generic

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Every sufficiently small positive multiple of a fixed perturbation
keeps a point inside the specified neighborhood. -/
theorem stays (v w : ι → κ → ℝ) (U : Set (ι → κ → ℝ))
    (hu : IsOpen U) (hv : v ∈ U) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), v + δ • w ∈ U := by
  have h : Continuous (fun δ : ℝ => v + δ • w) := by fun_prop
  have ht : Tendsto (fun δ : ℝ => v + δ • w) (𝓝[>] 0) (𝓝 v) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using h.tendsto 0
  exact ht.eventually (hu.eventually_mem hv)

omit [Fintype ι] [Fintype κ] in
theorem independent {J : Finset ι} (f : ↥J ↪ κ) (v w : ι → κ → ℝ)
    (hw : ∀ i j : ↥J, w i.val (f j) = if f i = f j then 1 else 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), LinearIndependent ℝ (fun j : ↥J => (v + δ • w) j.val) := by
  classical
  let M : Matrix ↥J ↥J ℝ := Matrix.of fun i j => -(v i.val (f j))
  have hco : 𝓝[>] (0 : ℝ) ≤ cofinite :=
    (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h)).trans
      (nhdsNE_le_cofinite 0)
  have hn : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∉ spectrum ℝ M := by
    apply Filter.Eventually.filter_mono hco
    change Set.Finite {δ | ¬ δ ∉ spectrum ℝ M}
    simpa using M.finite_spectrum
  filter_upwards [hn] with δ hδ
  let A := algebraMap ℝ (Matrix ↥J ↥J ℝ) δ - M
  have hunit : IsUnit A := spectrum.notMem_iff.mp hδ
  apply LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ f)
  have he : (LinearMap.funLeft ℝ ℝ f) ∘ (fun i : ↥J => (v + δ • w) i.val) = A.row := by
    funext i j
    change v i.val (f j) + δ * w i.val (f j) = A i j
    rw [hw]
    by_cases hij : i = j
    · subst j
      simp [A, M, Algebra.algebraMap_eq_smul_one, add_comm]
    · simp [A, M, Algebra.algebraMap_eq_smul_one, hij]
  rw [he]
  exact Matrix.linearIndependent_rows_of_isUnit hunit

/-- Force the prescribed support and the representatives condition on
a finite collection of subfamilies. -/
private theorem choose (s : ι → Finset κ) (T : Finset (Finset ι))
    (v₀ : ι → κ → ℝ) (hnn : ∀ i c, 0 ≤ v₀ i c)
    (hs : ∀ i c, c ∉ s i → v₀ i c = 0)
    (U : Set (ι → κ → ℝ)) (hu : IsOpen U) (hv : v₀ ∈ U) :
    ∃ v : ι → κ → ℝ, (∀ i c, c ∈ s i → 0 < v i c) ∧
      (∀ i c, c ∉ s i → v i c = 0) ∧ v ∈ U ∧
      ∀ J ∈ T, (∃ f : ↥J ↪ κ, ∀ j, f j ∈ s j.val) →
        LinearIndependent ℝ (fun j : ↥J => v j.val) := by
  classical
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  induction T using Finset.induction_on generalizing v₀ U with
  | empty =>
    let w := fun (i : ι) (c : κ) => if c ∈ s i then (1 : ℝ) else 0
    obtain ⟨δ,hδ,hu'⟩ := (hpos.and (stays v₀ w U hu hv)).exists
    refine ⟨v₀ + δ • w, ?_, ?_, hu', by simp⟩
    · intro i c h
      simpa [w,h] using add_pos_of_nonneg_of_pos (hnn i c) hδ
    · intro i c h
      simp [w,h,hs i c h]
  | @insert J T _ ih =>
    by_cases h : ∃ f : ↥J ↪ κ, ∀ j, f j ∈ s j.val
    · obtain ⟨f,hf⟩ := h
      let w := fun (i : ι) (c : κ) =>
        if hi : i ∈ J then if f ⟨i,hi⟩ = c then (1 : ℝ) else 0 else 0
      have hw : ∀ i j : ↥J, w i.val (f j) = if f i = f j then 1 else 0 := by
        intro i j
        simp [w]
      obtain ⟨δ,⟨hδ,hu'⟩,hind⟩ :=
        ((hpos.and (stays v₀ w U hu hv)).and (independent f v₀ w hw)).exists
      let V := {u : ι → κ → ℝ | LinearIndependent ℝ (fun j : ↥J => u j.val)}
      have hopen : IsOpen V := by
        have hct : Continuous (fun u : ι → κ → ℝ => fun j : ↥J => u j.val) :=
          continuous_pi fun j => continuous_apply j.val
        exact isOpen_setOfPred_linearIndependent.preimage hct
      have hnn' : ∀ i c, 0 ≤ (v₀ + δ • w) i c := by
        intro i c
        have h : 0 ≤ w i c := by unfold w; split_ifs <;> simp
        exact add_nonneg (hnn i c) (mul_nonneg hδ.le h)
      have hs' : ∀ i c, c ∉ s i → (v₀ + δ • w) i c = 0 := by
        intro i c hc
        have hw' : w i c = 0 := by
          unfold w
          split
          · rename_i hi
            exact ite_eq_right (show f ⟨i,hi⟩ ≠ c from fun he => hc (he ▸ hf ⟨i,hi⟩))
          · rfl
        simp [hs i c hc,hw']
      obtain ⟨v,hp,hz,⟨hvu,hvj⟩,ht⟩ := ih _ hnn' hs' _ (hu.inter hopen) ⟨hu',hind⟩
      refine ⟨v,hp,hz,hvu,?_⟩
      intro K hK hsys
      rcases Finset.mem_insert.mp hK with rfl | hk
      · exact hvj
      · exact ht K hk hsys
    · obtain ⟨v,hp,hz,hvu,ht⟩ := ih v₀ hnn hs U hu hv
      refine ⟨v,hp,hz,hvu,?_⟩
      intro K hK hsys
      rcases Finset.mem_insert.mp hK with rfl | hk
      · exact (h hsys).elim
      · exact ht K hk hsys

end Generic

/-- Generic vectors with prescribed positive supports can be chosen in
any open neighborhood of a nonnegative supported family. -/
theorem generic_open (s : ι → Finset κ) (v₀ : ι → κ → ℝ) (hnn : ∀ i c, 0 ≤ v₀ i c)
    (hs : ∀ i c, c ∉ s i → v₀ i c = 0) (U : Set (ι → κ → ℝ))
    (hu : IsOpen U) (hv : v₀ ∈ U) :
    ∃ v : ι → κ → ℝ, (∀ i c, c ∈ s i → 0 < v i c) ∧
      (∀ i c, c ∉ s i → v i c = 0) ∧ v ∈ U ∧
      ∀ J : Finset ι, (∃ f : ↥J ↪ κ, ∀ j, f j ∈ s j.val) →
        LinearIndependent ℝ (fun j : ↥J => v j.val) := by
  classical
  obtain ⟨v,hp,hz,hv',hi⟩ := Generic.choose s Finset.univ v₀ hnn hs U hu hv
  exact ⟨v,hp,hz,hv',fun J => hi J (Finset.mem_univ _)⟩

theorem generic (s : ι → Finset κ) (v₀ : ι → κ → ℝ) (hnn : ∀ i c, 0 ≤ v₀ i c)
    (hs : ∀ i c, c ∉ s i → v₀ i c = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ι → κ → ℝ, (∀ i c, c ∈ s i → 0 < v i c) ∧
      (∀ i c, c ∉ s i → v i c = 0) ∧ (∀ i c, |v i c - v₀ i c| < ε) ∧
      ∀ J : Finset ι, (∃ f : ↥J ↪ κ, ∀ j, f j ∈ s j.val) →
        LinearIndependent ℝ (fun j : ↥J => v j.val) := by
  obtain ⟨v,hp,hz,hv',hi⟩ := generic_open s v₀ hnn hs (Metric.ball v₀ ε)
    Metric.isOpen_ball (Metric.mem_ball_self hε)
  refine ⟨v,hp,hz,?_,hi⟩
  intro i c
  have h := Metric.mem_ball.mp hv'
  rw [dist_eq_norm] at h
  rw [← Real.norm_eq_abs]
  exact lt_of_le_of_lt (norm_le_pi_norm ((v-v₀) i) c)
    (lt_of_le_of_lt (norm_le_pi_norm (v-v₀) i) h)

end K5
