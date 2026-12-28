import K5.Records
import K5.Generic

/-! Separating functionals for opposite chains. At a tight pair,
identify the two large ranks on each side before perturbing. -/
namespace K5.Pattern
open Finset
variable {m t : ℕ}

/-- The separator is a single linear functional for the given pair of flags. -/
def Seps {ι : Type} (X Y : Finset ι) (v : ι → Fin t → ℝ) :=
  ∃ l : (Fin t → ℝ) →ₗ[ℝ] ℝ, (∀ x ∈ X, 0 < l (v x)) ∧ (∀ y ∈ Y, l (v y) < 0)

theorem sep_of_indep {ι : Type} [DecidableEq ι] (X Y : Finset ι)
    (hxy : Disjoint X Y) (v : ι → Fin t → ℝ)
    (hi : LinearIndependent ℝ (fun i : ↥(X ∪ Y) => v i.val)) : Seps X Y v := by
  let f : ↥(X ∪ Y) → Fin t → ℝ := fun i => v i.val
  let c : ↥(X ∪ Y) → ℝ := fun i => if i.val ∈ X then 1 else -1
  obtain ⟨g,hg⟩ := (Finsupp.linearCombination ℝ f).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let l := (Finsupp.linearCombination ℝ c).comp g
  have val (i : ↥(X ∪ Y)) : l (v i.val) = c i := by
    have h := DFunLike.congr_fun hg (Finsupp.single i 1)
    simp only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,
      LinearMap.id_apply] at h
    change (Finsupp.linearCombination ℝ c) (g (f i)) = _
    rw [h,Finsupp.linearCombination_single,one_smul]
  refine ⟨l,?_,?_⟩
  · intro x hx
    have h := val ⟨x,mem_union_left _ hx⟩
    simpa [c,hx] using (show 0 < l (v x) from by rw [h]; simp [c,hx])
  · intro y hy
    have h := val ⟨y,mem_union_right _ hy⟩
    rw [h]
    simp [c,disjoint_left.mp hxy.symm hy]

theorem open_seps (X Y : Flags m) :
    IsOpen {v : Side m → Fin t → ℝ | Seps X Y v} := by
  classical
  let U := fun (l : (Fin t → ℝ) →ₗ[ℝ] ℝ) =>
    {v : Side m → Fin t → ℝ | (∀ x ∈ X, 0 < l (v x)) ∧ (∀ y ∈ Y, l (v y) < 0)}
  have he : {v : Side m → Fin t → ℝ | Seps X Y v} = ⋃ l, U l := by
    ext v; simp [Seps,U]
  rw [he]
  refine isOpen_iUnion fun l => ?_
  have oc (x : Side m) : Continuous (fun v : Side m → Fin t → ℝ => l (v x)) :=
    l.continuous_of_finiteDimensional.comp (continuous_apply x)
  have eq : U l = (⋂ x ∈ X, {v | 0 < l (v x)}) ∩ (⋂ y ∈ Y, {v | l (v y) < 0}) := by
    ext v; simp [U]
  rw [eq]
  apply IsOpen.inter
  · exact isOpen_biInter_finset fun x _ => isOpen_lt continuous_const (oc x)
  · exact isOpen_biInter_finset fun y _ => isOpen_lt (oc y) continuous_const

/-- The desired simultaneous separation survives a perturbation from
auxiliary supports to the full supports. -/
theorem separating (p : Pattern m t) :
    ∃ v : Side m → Fin t → ℝ, (∀ x c, c ∈ p.S x → 0 < v x c) ∧
      (∀ x c, c ∉ p.S x → v x c = 0) ∧
      (∀ X Y : Flags m, Opposed X Y → Seps X Y v) := by
  classical
  obtain ⟨u,hup,huz,_,hui⟩ := generic_open p.tags (fun _ _ => 0) (fun _ _ => le_rfl)
    (fun _ _ _ => rfl) Set.univ isOpen_univ (Set.mem_univ _)
  let v₀ := fun x => u (p.tag x)
  have nn : ∀ x c, 0 ≤ v₀ x c := by
    intro x c
    by_cases h : c ∈ p.tags (p.tag x)
    · exact (hup _ _ h).le
    · exact (huz _ _ h).ge
  have hz : ∀ x c, c ∉ p.S x → v₀ x c = 0 := fun x c hn =>
    huz _ _ (fun h => hn (p.tag_sub x h))
  let U : Set (Side m → Fin t → ℝ) := ⋂ X : Flags m, ⋂ Y : Flags m,
    ⋂ (_ : Opposed X Y ∧ Special p X Y), {v | Seps X Y v}
  have hu : IsOpen U := isOpen_iInter_of_finite fun X => isOpen_iInter_of_finite fun Y =>
    isOpen_iInter_of_finite fun _ => open_seps X Y
  have hv : v₀ ∈ U := by
    refine Set.mem_iInter.mpr fun X => Set.mem_iInter.mpr fun Y => Set.mem_iInter.mpr fun h => ?_
    obtain ⟨hd,hh⟩ := p.hall_special h.1 h.2
    obtain ⟨l,hl,hr⟩ := sep_of_indep _ _ hd u (hui _ hh.matching)
    exact ⟨l,fun x hx => hl _ (mem_image_of_mem _ hx),
      fun y hy => hr _ (mem_image_of_mem _ hy)⟩
  obtain ⟨v,hp,hv0,hmem,hi⟩ := generic_open p.S v₀ nn hz U hu hv
  refine ⟨v,hp,hv0,?_⟩
  intro X Y h
  by_cases he : Special p X Y
  · exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hmem X) Y) ⟨h,he⟩
  exact sep_of_indep X Y h.separate v (hi _ (p.hall_ordinary h he).matching)

end K5.Pattern
