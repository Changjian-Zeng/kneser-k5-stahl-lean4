import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import K5.Core.Basic

namespace K5.Schrijver

/-!
# Purely Combinatorial Cubical Ky Fan & Tucker Lemmas on `[-N, N]^d`

Formalizes the constructive parity proof of Ky Fan's generalization of Tucker's lemma
(Freund–Todd 1981; Prescott–Su 2005) on the centrally symmetric quadrant triangulation of
the discrete `d`-cube `[-N, N]^d ⊂ ℤ^d`, using **zero** topology and **zero** real numbers:

1. **Fixed-point-free involution parity (`card_mod_two_of_involution`)**:
   on any finite set `A`, a fixed-point-free involution on `A \ B` gives `A.card % 2 = B.card % 2`.
2. **Alternating signed-tuple facet parity (`posAlt_facet_parity`)**:
   for an `(m + 1)`-tuple `f : Fin (m + 1) → ℤ` of nonzero, non-complementary integer labels
   (`f i + f j ≠ 0`), the number of facet indices `k : Fin (m + 1)` whose deletion `f ∘ k.succAbove`
   is positive-first alternating has parity `1` iff `f` itself is alternating, and `0` otherwise.
3. **Explicit pseudomanifold involutions (`flipBd`, `flipHemi`)**:
   each `d`-simplex of `[-N, N]^d` is uniquely represented by `(σ, a, π)` with closed-form
   vertices `simplexVertex s k r`. Double counting modulo `2` across `B_d` and the upper
   hemisphere `H_{d-1}^+` telescopes by dimension induction `d → d - 1` down to `d = 1`,
   proving `cubical_ky_fan_parity` and `cubical_tucker_lemma`.
-/

/-! ## Section 1: Finite Involution Parity Lemma -/

theorem even_card_of_fixed_point_free_involution {α : Type} [DecidableEq α]
    (I : Finset α) (mate : α → α)
    (hclosed : ∀ x ∈ I, mate x ∈ I)
    (hinv : ∀ x ∈ I, mate (mate x) = x)
    (hne : ∀ x ∈ I, mate x ≠ x) :
    I.card % 2 = 0 := by
  generalize hn : I.card = n
  induction n using Nat.strongRecOn generalizing I with
  | ind n ih =>
    by_cases hemp : I = ∅
    · subst hemp; simp at hn; omega
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let y := mate x
      have hy : y ∈ I := hclosed x hx
      have hyx : y ≠ x := hne x hx
      have hy_er : y ∈ I.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
      let I' := (I.erase x).erase y
      have hcard' : I'.card + 2 = n := by
        have c1 : (I.erase x).card + 1 = I.card := Finset.card_erase_add_one hx
        have c2 : I'.card + 1 = (I.erase x).card := Finset.card_erase_add_one hy_er
        omega
      have hclosed' : ∀ z ∈ I', mate z ∈ I' := by
        intro z hz
        have hz_er : z ∈ I.erase x := Finset.mem_of_mem_erase hz
        have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
        have hzx : z ≠ x := (Finset.mem_erase.mp hz_er).1
        have hzI : z ∈ I := Finset.mem_of_mem_erase hz_er
        have hmzI : mate z ∈ I := hclosed z hzI
        have hmzx : mate z ≠ x := by
          intro h
          have : mate (mate z) = mate x := congrArg mate h
          rw [hinv z hzI] at this
          exact hzy this
        have hmzy : mate z ≠ y := by
          intro h
          have : mate (mate z) = mate y := congrArg mate h
          rw [hinv z hzI, hinv x hx] at this
          exact hzx this
        exact Finset.mem_erase.mpr ⟨hmzy, Finset.mem_erase.mpr ⟨hmzx, hmzI⟩⟩
      have hsub : I' ⊆ I := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have h0 := ih I'.card (by omega) I'
        hclosed' (fun z hz => hinv z (hsub hz)) (fun z hz => hne z (hsub hz)) rfl
      omega

theorem card_mod_two_of_involution {α : Type} [DecidableEq α]
    (A : Finset α) (isBdry : α → Prop) [DecidablePred isBdry] (mate : α → α)
    (hclosed : ∀ x ∈ A, ¬ isBdry x → mate x ∈ A ∧ ¬ isBdry (mate x))
    (hinv : ∀ x ∈ A, ¬ isBdry x → mate (mate x) = x)
    (hne : ∀ x ∈ A, ¬ isBdry x → mate x ≠ x) :
    A.card % 2 = (A.filter isBdry).card % 2 := by
  let B := A.filter isBdry
  let I := A.filter fun x => ¬ isBdry x
  have hsplit : B.card + I.card = A.card :=
    Finset.card_filter_add_card_filter_not isBdry
  have hI_even : I.card % 2 = 0 := by
    refine even_card_of_fixed_point_free_involution I mate ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxA, hnb⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr (hclosed x hxA hnb)
    · intro x hx
      obtain ⟨hxA, hnb⟩ := Finset.mem_filter.mp hx
      exact hinv x hxA hnb
    · intro x hx
      obtain ⟨hxA, hnb⟩ := Finset.mem_filter.mp hx
      exact hne x hxA hnb
  change A.card % 2 = B.card % 2
  omega

/-! ## Section 2: Alternating Signed Tuples & Prescott–Su Facet Parity Lemma -/

def tupleRank {m : ℕ} (g : Fin m → ℤ) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin m => (g j).natAbs < (g i).natAbs).card

def IsPosAltFn {m : ℕ} (g : Fin m → ℤ) : Prop :=
  Function.Injective (fun i : Fin m => (g i).natAbs) ∧
    ∀ i : Fin m, (0 < g i ↔ tupleRank g i % 2 = 0)

def IsNegAltFn {m : ℕ} (g : Fin m → ℤ) : Prop :=
  Function.Injective (fun i : Fin m => (g i).natAbs) ∧
    ∀ i : Fin m, (g i < 0 ↔ tupleRank g i % 2 = 0)

def IsAltFn {m : ℕ} (g : Fin m → ℤ) : Prop :=
  IsPosAltFn g ∨ IsNegAltFn g

instance {m : ℕ} (g : Fin m → ℤ) : Decidable (IsPosAltFn g) := by
  unfold IsPosAltFn Function.Injective; infer_instance

instance {m : ℕ} (g : Fin m → ℤ) : Decidable (IsNegAltFn g) := by
  unfold IsNegAltFn Function.Injective; infer_instance

instance {m : ℕ} (g : Fin m → ℤ) : Decidable (IsAltFn g) := by
  unfold IsAltFn; infer_instance

theorem isPosAltFn_neg_iff {m : ℕ} {g : Fin m → ℤ} (hno0 : ∀ i, g i ≠ 0) :
    IsPosAltFn (fun i => -g i) ↔ IsNegAltFn g := by
  have hrk : ∀ i : Fin m, tupleRank (fun j => -g j) i = tupleRank g i := by
    intro i; unfold tupleRank; simp [Int.natAbs_neg]
  unfold IsPosAltFn IsNegAltFn
  simp only [Int.natAbs_neg, hrk]
  constructor
  · rintro ⟨hinj, hall⟩
    refine ⟨hinj, fun i => ?_⟩
    have h := hall i
    have h0 := hno0 i
    omega
  · rintro ⟨hinj, hall⟩
    refine ⟨hinj, fun i => ?_⟩
    have h := hall i
    have h0 := hno0 i
    omega

theorem isPosAltFn_comp_equiv {m : ℕ} (g : Fin m → ℤ) (e : Fin m ≃ Fin m) :
    IsPosAltFn (g ∘ e) ↔ IsPosAltFn g := by
  have hrk : ∀ i : Fin m, tupleRank (g ∘ e) i = tupleRank g (e i) := by
    intro i
    unfold tupleRank
    refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact e.injective h
    · intro k hk
      exact ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [Function.comp] using (Finset.mem_filter.mp hk).2⟩, e.apply_symm_apply k⟩
  unfold IsPosAltFn
  constructor
  · rintro ⟨hinj, hall⟩
    refine ⟨fun a b hab => ?_, fun k => ?_⟩
    · have := hinj (show (g (e (e.symm a))).natAbs = (g (e (e.symm b))).natAbs by simpa using hab)
      simpa using congrArg e this
    · have h := hall (e.symm k)
      rw [hrk (e.symm k), e.apply_symm_apply] at h
      simpa [Function.comp] using h
  · rintro ⟨hinj, hall⟩
    refine ⟨fun a b hab => e.injective (hinj hab), fun i => ?_⟩
    rw [hrk i]
    exact hall (e i)

theorem isNegAltFn_comp_equiv {m : ℕ} (g : Fin m → ℤ) (e : Fin m ≃ Fin m) :
    IsNegAltFn (g ∘ e) ↔ IsNegAltFn g := by
  have hrk : ∀ i : Fin m, tupleRank (g ∘ e) i = tupleRank g (e i) := by
    intro i
    unfold tupleRank
    refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact e.injective h
    · intro k hk
      exact ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [Function.comp] using (Finset.mem_filter.mp hk).2⟩, e.apply_symm_apply k⟩
  unfold IsNegAltFn
  constructor
  · rintro ⟨hinj, hall⟩
    refine ⟨fun a b hab => ?_, fun k => ?_⟩
    · have := hinj (show (g (e (e.symm a))).natAbs = (g (e (e.symm b))).natAbs by simpa using hab)
      simpa using congrArg e this
    · have h := hall (e.symm k)
      rw [hrk (e.symm k), e.apply_symm_apply] at h
      simpa [Function.comp] using h
  · rintro ⟨hinj, hall⟩
    refine ⟨fun a b hab => e.injective (hinj hab), fun i => ?_⟩
    rw [hrk i]
    exact hall (e i)

theorem not_isAltFn_of_bounded {d : ℕ} (f : Fin (d + 1) → ℤ)
    (hbnd : ∀ i, 1 ≤ (f i).natAbs ∧ (f i).natAbs ≤ d) :
    ¬ IsAltFn f := by
  rintro (⟨hinj, _⟩ | ⟨hinj, _⟩)
  all_goals
    let img := Finset.univ.image (fun i : Fin (d + 1) => (f i).natAbs)
    have hcard : img.card = d + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsub : img ⊆ Finset.Icc 1 d := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr (hbnd i)
    have hle : img.card ≤ (Finset.Icc 1 d).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    omega

/-- When `i ↦ (f i).natAbs` is strictly increasing on `Fin n`, `tupleRank f i = i.val`. -/
private theorem tupleRank_of_strictMono {n : ℕ} {f : Fin n → ℤ}
    (hmono : StrictMono (fun i : Fin n => (f i).natAbs)) (i : Fin n) :
    tupleRank f i = i.val := by
  unfold tupleRank
  have heq : (Finset.univ.filter fun j : Fin n => (f j).natAbs < (f i).natAbs) =
      Finset.univ.filter (fun j : Fin n => j < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmono.lt_iff_lt
  rw [heq]
  have hbij : (Finset.univ.filter fun j : Fin n => j < i).card =
      (Finset.univ : Finset (Fin i.val)).card := by
    refine Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin i.val))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => Fin.ext (congrArg (fun x : Fin i.val => x.val) h)) ?_
    intro k _
    exact ⟨⟨k.val, k.isLt.trans i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Sorting equivalence when `i ↦ (f i).natAbs` is injective. -/
private noncomputable def rkEquiv {n : ℕ} (f : Fin n → ℤ)
    (hinj : Function.Injective (fun i : Fin n => (f i).natAbs)) : Fin n ≃ Fin n := by
  let rkFin : Fin n → Fin n := fun i =>
    ⟨tupleRank f i, by
      unfold tupleRank
      have hsub : (Finset.univ.filter fun j : Fin n => (f j).natAbs < (f i).natAbs) ⊆
          Finset.univ.erase i := by
        intro j hj
        refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ j⟩
        subst h
        exact Nat.lt_irrefl _ (Finset.mem_filter.mp hj).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
      have := i.isLt
      omega⟩
  have hrk_lt : ∀ {a b : Fin n}, (f a).natAbs < (f b).natAbs → (rkFin a).val < (rkFin b).val := by
    intro a b hab
    change tupleRank f a < tupleRank f b
    unfold tupleRank
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩, by simp⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans hab⟩
  have hrk_inj : Function.Injective rkFin := by
    intro a b heq
    by_contra hne
    have hne_abs : (f a).natAbs ≠ (f b).natAbs := fun h => hne (hinj h)
    rcases Nat.lt_or_gt_of_ne hne_abs with hlt | hgt
    · have := hrk_lt hlt; rw [heq] at this; exact Nat.lt_irrefl _ this
    · have := hrk_lt hgt; rw [heq] at this; exact Nat.lt_irrefl _ this
  exact Equiv.ofBijective rkFin ((Fintype.bijective_iff_injective_and_card rkFin).mpr ⟨hrk_inj, rfl⟩)

private theorem rkEquiv_strictMono {n : ℕ} (f : Fin n → ℤ)
    (hinj : Function.Injective (fun i : Fin n => (f i).natAbs)) :
    StrictMono (fun i : Fin n => (f ((rkEquiv f hinj).symm i)).natAbs) := by
  intro i j hij
  let e := rkEquiv f hinj
  by_contra hnot
  have hle : (f (e.symm j)).natAbs ≤ (f (e.symm i)).natAbs := Nat.le_of_not_lt hnot
  by_cases heq_abs : (f (e.symm j)).natAbs = (f (e.symm i)).natAbs
  · have := e.symm.injective (hinj heq_abs)
    omega
  · have hlt_abs : (f (e.symm j)).natAbs < (f (e.symm i)).natAbs :=
      Nat.lt_of_le_of_ne hle heq_abs
    have hrk : tupleRank f (e.symm j) < tupleRank f (e.symm i) := by
      unfold tupleRank
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_abs⟩, by simp⟩
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.trans hlt_abs⟩
    have h1 : (e (e.symm j)).val = tupleRank f (e.symm j) := by
      change (rkEquiv f hinj (e.symm j)).val = _
      unfold rkEquiv
      rw [Equiv.ofBijective_apply]
    have h2 : (e (e.symm i)).val = tupleRank f (e.symm i) := by
      change (rkEquiv f hinj (e.symm i)).val = _
      unfold rkEquiv
      rw [Equiv.ofBijective_apply]
    rw [e.apply_symm_apply] at h1 h2
    omega

/-- Facet parity on a strictly `natAbs`-increasing tuple `s : Fin (m + 1) → ℤ` with no zeros. -/
private theorem posAlt_facet_parity_sorted {m : ℕ} (s : Fin (m + 1) → ℤ)
    (hno0 : ∀ i, s i ≠ 0)
    (hmono : StrictMono (fun i : Fin (m + 1) => (s i).natAbs)) :
    (Finset.univ.filter fun k : Fin (m + 1) => IsPosAltFn (s ∘ k.succAbove)).card % 2 =
      if IsAltFn s then 1 else 0 := by
  have hinj_s : Function.Injective (fun i : Fin (m + 1) => (s i).natAbs) := hmono.injective
  have hpos_iff : ∀ k : Fin (m + 1),
      IsPosAltFn (s ∘ k.succAbove) ↔
        (∀ t : Fin m, (0 < s (k.succAbove t) ↔ t.val % 2 = 0)) := by
    intro k
    have hmono_k : StrictMono (fun t : Fin m => (s (k.succAbove t)).natAbs) :=
      hmono.comp (Fin.strictMono_succAbove k)
    unfold IsPosAltFn
    have hrk : ∀ t : Fin m, tupleRank (s ∘ k.succAbove) t = t.val :=
      tupleRank_of_strictMono hmono_k
    simp only [Function.comp_apply, hrk]
    exact ⟨fun h => h.2, fun h => ⟨hmono_k.injective, h⟩⟩
  have hS_pos : IsPosAltFn s ↔ ∀ i : Fin (m + 1), (0 < s i ↔ i.val % 2 = 0) := by
    unfold IsPosAltFn
    simp only [tupleRank_of_strictMono hmono]
    exact ⟨fun h => h.2, fun h => ⟨hinj_s, h⟩⟩
  have hS_neg : IsNegAltFn s ↔ ∀ i : Fin (m + 1), (0 < s i ↔ i.val % 2 = 1) := by
    unfold IsNegAltFn
    simp only [tupleRank_of_strictMono hmono]
    refine ⟨fun h i => ?_, fun h => ⟨hinj_s, fun i => ?_⟩⟩
    · have hi := h.2 i; have h0 := hno0 i; omega
    · have hi := h i; have h0 := hno0 i; omega
  classical
  let good : Fin (m + 1) → Prop := fun i => (0 < s i ↔ i.val % 2 = 0)
  have hfacet_good : ∀ k : Fin (m + 1),
      IsPosAltFn (s ∘ k.succAbove) ↔
        (∀ i : Fin (m + 1), i < k → good i) ∧
        (∀ i : Fin (m + 1), k < i → ¬ good i) := by
    intro k
    rw [hpos_iff k]
    constructor
    · intro hk
      refine ⟨fun i hik => ?_, fun i hki => ?_⟩
      · let t : Fin m := ⟨i.val, by have := k.isLt; omega⟩
        have hsucc : k.succAbove t = i := by
          rw [Fin.succAbove_of_castSucc_lt k t hik]; rfl
        have ht := hk t
        rw [hsucc] at ht
        exact ht
      · let t : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hle : k ≤ t.castSucc := show k.val ≤ i.val - 1 by omega
        have hsucc : k.succAbove t = i := by
          rw [Fin.succAbove_of_le_castSucc k t hle]
          exact Fin.ext (show i.val - 1 + 1 = i.val by omega)
        have ht := hk t
        rw [hsucc] at ht
        unfold good
        have hmod : (i.val - 1) % 2 = 0 ↔ i.val % 2 = 1 := by omega
        change (0 < s i ↔ (i.val - 1) % 2 = 0) at ht
        rw [hmod] at ht
        intro hg
        by_cases hsi : 0 < s i
        · have h1 := ht.mp hsi; have h2 := hg.mp hsi; omega
        · have h1 : i.val % 2 ≠ 1 := fun h => hsi (ht.mpr h)
          have h2 : i.val % 2 ≠ 0 := fun h => hsi (hg.mpr h)
          omega
    · rintro ⟨hpre, hsuf⟩ t
      by_cases htk : t.castSucc < k
      · rw [Fin.succAbove_of_castSucc_lt k t htk]
        exact hpre t.castSucc htk
      · have hle : k ≤ t.castSucc := Fin.not_lt.mp htk
        rw [Fin.succAbove_of_le_castSucc k t hle]
        have hki : k < t.succ := Nat.lt_succ_of_le hle
        have hng := hsuf t.succ hki
        unfold good at hng
        have : t.succ.val = t.val + 1 := rfl
        constructor
        · intro hp
          by_contra hodd
          apply hng
          exact ⟨fun _ => by omega, fun _ => hp⟩
        · intro hev
          by_contra hnp
          apply hng
          exact ⟨fun hp => (hnp hp).elim, fun h2 => by omega⟩
  let S_facets := Finset.univ.filter fun k : Fin (m + 1) => IsPosAltFn (s ∘ k.succAbove)
  by_cases hall_good : ∀ i : Fin (m + 1), good i
  · have hpos : IsPosAltFn s := hS_pos.mpr hall_good
    have halt : IsAltFn s := Or.inl hpos
    have hS_eq : S_facets = {Fin.last m} := by
      ext k
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, hfacet_good k]
      constructor
      · rintro ⟨_, hsuf⟩
        by_contra hne
        have hkl : k < Fin.last m := by
          have := k.isLt
          have : k.val ≠ m := fun h => hne (Fin.ext h)
          exact show k.val < m by omega
        exact hsuf (Fin.last m) hkl (hall_good (Fin.last m))
      · rintro rfl
        exact ⟨fun i _ => hall_good i, fun i hi => (Nat.not_lt.mpr (Fin.le_last i) hi).elim⟩
    change S_facets.card % 2 = if IsAltFn s then 1 else 0
    simp [hS_eq, halt]
  · push Not at hall_good
    let badSet : Finset (Fin (m + 1)) := Finset.univ.filter fun i => ¬ good i
    have hbad_ne : badSet.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hall_good
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let p : Fin (m + 1) := badSet.min' hbad_ne
    have hp_not_good : ¬ good p :=
      (Finset.mem_filter.mp (Finset.min'_mem badSet hbad_ne)).2
    have hpre_p : ∀ i : Fin (m + 1), i < p → good i := by
      intro i hip
      by_contra hng
      exact Nat.not_le.mpr hip (Finset.min'_le badSet i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hng⟩))
    have hnot_pos : ¬ IsPosAltFn s := fun hp_alt => hp_not_good (hS_pos.mp hp_alt p)
    by_cases hp0 : p.val = 0
    · have hp_eq0 : p = ⟨0, by omega⟩ := Fin.ext hp0
      have hneg_iff_tail : IsNegAltFn s ↔ ∀ i : Fin (m + 1), p < i → ¬ good i := by
        rw [hS_neg]
        constructor
        · intro hneg i _ hg
          have h1 := hneg i; unfold good at hg
          by_cases hsi : 0 < s i
          · have := h1.mp hsi; have := hg.mp hsi; omega
          · have : i.val % 2 ≠ 1 := fun h => hsi (h1.mpr h)
            have : i.val % 2 ≠ 0 := fun h => hsi (hg.mpr h)
            omega
        · intro htail i
          have hng : ¬ good i := by
            by_cases hi0 : i = p
            · subst hi0; exact hp_not_good
            · exact htail i (by
                rw [hp_eq0]
                exact Nat.pos_of_ne_zero fun h => hi0 (Fin.ext (h.trans hp0.symm)))
          unfold good at hng
          constructor
          · intro hpos_i; by_contra hno1; apply hng; exact ⟨fun _ => by omega, fun _ => hpos_i⟩
          · intro hmod1; by_contra hnpi; apply hng; exact ⟨fun hpi => (hnpi hpi).elim, fun hm0 => by omega⟩
      by_cases hneg : IsNegAltFn s
      · have halt : IsAltFn s := Or.inr hneg
        have hS_eq : S_facets = {p} := by
          ext k
          rw [Finset.mem_filter, Finset.mem_singleton]
          simp only [Finset.mem_univ, true_and, hfacet_good k]
          constructor
          · rintro ⟨hpre, _⟩
            by_contra hne
            have hpk : p < k := by
              rw [hp_eq0]
              exact Nat.pos_of_ne_zero fun h => hne (Fin.ext (h.trans hp0.symm))
            exact hp_not_good (hpre p hpk)
          · rintro rfl
            exact ⟨fun i hi => (Nat.not_lt_zero i.val (by rw [← hp0]; exact hi)).elim,
              hneg_iff_tail.mp hneg⟩
        change S_facets.card % 2 = if IsAltFn s then 1 else 0
        simp [hS_eq, halt]
      · have hnalt : ¬ IsAltFn s := by
          rintro (h1 | h2); exact hnot_pos h1; exact hneg h2
        have hS_eq : S_facets = ∅ := by
          ext k
          simp only [S_facets, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, hfacet_good k]
          rintro ⟨hpre, hsuf⟩
          by_cases hkp : k = p
          · subst hkp; exact hneg (hneg_iff_tail.mpr hsuf)
          · have hpk : p < k := by
              rw [hp_eq0]
              exact Nat.pos_of_ne_zero fun h => hkp (Fin.ext (h.trans hp0.symm))
            exact hp_not_good (hpre p hpk)
        change S_facets.card % 2 = if IsAltFn s then 1 else 0
        simp [hS_eq, hnalt]
    · have hg0 : good ⟨0, by omega⟩ := hpre_p ⟨0, by omega⟩ (Nat.pos_of_ne_zero hp0)
      have hnot_neg : ¬ IsNegAltFn s := by
        intro hneg
        have h1 := hS_neg.mp hneg ⟨0, by omega⟩
        unfold good at hg0
        simp at h1 hg0
        omega
      have hnalt : ¬ IsAltFn s := by
        rintro (h1 | h2); exact hnot_pos h1; exact hnot_neg h2
      let pm1 : Fin (m + 1) := ⟨p.val - 1, by have := p.isLt; omega⟩
      have hpm1_ne_p : pm1 ≠ p := fun h => by have := congrArg Fin.val h; simp [pm1] at this; omega
      by_cases hsuf_p : ∀ i : Fin (m + 1), p < i → ¬ good i
      · have hS_eq : S_facets = {pm1, p} := by
          ext k
          simp only [S_facets, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, hfacet_good k]
          constructor
          · rintro ⟨hpre, hsuf⟩
            have hkle : k.val ≤ p.val := by
              by_contra hgt
              exact hp_not_good (hpre p (show p.val < k.val by omega))
            have hge : p.val - 1 ≤ k.val := by
              by_contra hlt
              have hk_lt_pm1 : k < pm1 := show k.val < p.val - 1 by omega
              exact hsuf pm1 hk_lt_pm1 (hpre_p pm1 (show p.val - 1 < p.val by omega))
            by_cases hkp : k.val = p.val
            · right; exact Fin.ext hkp
            · left; exact Fin.ext (show k.val = p.val - 1 by omega)
          · rintro (rfl | rfl)
            · refine ⟨fun i hi => hpre_p i (show i.val < p.val by have : i.val < p.val - 1 := hi; omega),
                fun i hi => ?_⟩
              by_cases hip : i = p
              · subst hip; exact hp_not_good
              · exact hsuf_p i (show p.val < i.val by
                  have : p.val - 1 < i.val := hi
                  have : i.val ≠ p.val := fun h => hip (Fin.ext h)
                  omega)
            · exact ⟨hpre_p, hsuf_p⟩
        change S_facets.card % 2 = if IsAltFn s then 1 else 0
        rw [hS_eq, Finset.card_pair hpm1_ne_p]
        simp [hnalt]
      · have hS_eq : S_facets = ∅ := by
          ext k
          simp only [S_facets, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, hfacet_good k]
          rintro ⟨hpre, hsuf⟩
          have hkle : k.val ≤ p.val := by
            by_contra hgt
            exact hp_not_good (hpre p (show p.val < k.val by omega))
          exact hsuf_p fun i hip => hsuf i (show k.val < i.val by have : p.val < i.val := hip; omega)
        change S_facets.card % 2 = if IsAltFn s then 1 else 0
        simp [hS_eq, hnalt]

/-- **General Prescott–Su Facet Parity Lemma** for any `(m + 1)`-tuple `f : Fin (m + 1) → ℤ`
with no zeros and no complementary pair (`f i + f j ≠ 0`). -/
theorem posAlt_facet_parity {m : ℕ} (f : Fin (m + 1) → ℤ)
    (hno0 : ∀ i, f i ≠ 0) (hnocomp : ∀ i j, f i + f j ≠ 0) :
    (Finset.univ.filter fun k : Fin (m + 1) => IsPosAltFn (f ∘ k.succAbove)).card % 2 =
      if IsAltFn f then 1 else 0 := by
  let embSub (c : Fin (m + 1)) : Fin m ≃ {x : Fin (m + 1) // x ≠ c} :=
    Equiv.ofBijective
      (fun t : Fin m => ⟨c.succAbove t, Fin.succAbove_ne c t⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun t₁ t₂ h => Fin.succAbove_right_injective (congrArg Subtype.val h),
         by simp [Fintype.card_subtype_compl]⟩)
  have hperm_inv : ∀ (g : Fin (m + 1) → ℤ) (e : Fin (m + 1) ≃ Fin (m + 1)),
      (Finset.univ.filter fun k : Fin (m + 1) => IsPosAltFn ((g ∘ e) ∘ k.succAbove)).card =
      (Finset.univ.filter fun k' : Fin (m + 1) => IsPosAltFn (g ∘ k'.succAbove)).card := by
    intro g e
    refine Finset.card_bij (fun k _ => e k) ?_ (fun k₁ _ k₂ _ h => e.injective h) ?_
    · intro k hk
      have hpos : IsPosAltFn ((g ∘ e) ∘ k.succAbove) := (Finset.mem_filter.mp hk).2
      let toSub : {x : Fin (m + 1) // x ≠ k} ≃ {y : Fin (m + 1) // y ≠ e k} :=
        { toFun := fun x => ⟨e x.1, fun h => x.2 (e.injective h)⟩
          invFun := fun y => ⟨e.symm y.1,
            fun h => y.2 ((e.apply_symm_apply y.1).symm.trans (congrArg e h))⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
      let ek : Fin m ≃ Fin m := (embSub k).trans (toSub.trans (embSub (e k)).symm)
      have hek_eq : ((g ∘ (e k).succAbove) ∘ ek) = ((g ∘ e) ∘ k.succAbove) := by
        funext t
        have hval : (e k).succAbove (ek t) = e (k.succAbove t) := by
          have hv : ((embSub (e k)) (ek t)).1 = (toSub (embSub k t)).1 :=
            congrArg Subtype.val ((embSub (e k)).apply_symm_apply (toSub (embSub k t)))
          have hl : ((embSub (e k)) (ek t)).1 = (e k).succAbove (ek t) := by
            unfold embSub; rw [Equiv.ofBijective_apply]
          have hr : (toSub (embSub k t)).1 = e (k.succAbove t) := by
            change e (embSub k t).1 = _; unfold embSub; rw [Equiv.ofBijective_apply]
          exact hl.symm.trans (hv.trans hr)
        change g ((e k).succAbove (ek t)) = g (e (k.succAbove t))
        rw [hval]
      rw [← hek_eq, isPosAltFn_comp_equiv] at hpos
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
    · intro k' hk'
      refine ⟨e.symm k', ?_, e.apply_symm_apply k'⟩
      have hpos : IsPosAltFn (g ∘ k'.succAbove) := (Finset.mem_filter.mp hk').2
      let k := e.symm k'
      have hk_eq : e k = k' := e.apply_symm_apply k'
      let toSub : {x : Fin (m + 1) // x ≠ k} ≃ {y : Fin (m + 1) // y ≠ e k} :=
        { toFun := fun x => ⟨e x.1, fun h => x.2 (e.injective h)⟩
          invFun := fun y => ⟨e.symm y.1,
            fun h => y.2 ((e.apply_symm_apply y.1).symm.trans (congrArg e h))⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
      let ek : Fin m ≃ Fin m := (embSub k).trans (toSub.trans (embSub (e k)).symm)
      have hek_eq : ((g ∘ (e k).succAbove) ∘ ek) = ((g ∘ e) ∘ k.succAbove) := by
        funext t
        have hval : (e k).succAbove (ek t) = e (k.succAbove t) := by
          have hv : ((embSub (e k)) (ek t)).1 = (toSub (embSub k t)).1 :=
            congrArg Subtype.val ((embSub (e k)).apply_symm_apply (toSub (embSub k t)))
          have hl : ((embSub (e k)) (ek t)).1 = (e k).succAbove (ek t) := by
            unfold embSub; rw [Equiv.ofBijective_apply]
          have hr : (toSub (embSub k t)).1 = e (k.succAbove t) := by
            change e (embSub k t).1 = _; unfold embSub; rw [Equiv.ofBijective_apply]
          exact hl.symm.trans (hv.trans hr)
        change g ((e k).succAbove (ek t)) = g (e (k.succAbove t))
        rw [hval]
      rw [← hk_eq] at hpos
      have hpos' : IsPosAltFn ((g ∘ e) ∘ k.succAbove) := by
        rw [← hek_eq]
        exact (isPosAltFn_comp_equiv _ ek).mpr hpos
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos'⟩
  by_cases hinj : Function.Injective (fun i : Fin (m + 1) => (f i).natAbs)
  · let e := rkEquiv f hinj
    let s := f ∘ e.symm
    have hfs : f = s ∘ e := by funext i; simp [s, Function.comp]
    have halt_iff : IsAltFn f ↔ IsAltFn s := by
      rw [hfs]
      exact or_congr (isPosAltFn_comp_equiv s e) (isNegAltFn_comp_equiv s e)
    have hcard_eq :
        (Finset.univ.filter fun k : Fin (m + 1) => IsPosAltFn (f ∘ k.succAbove)).card =
        (Finset.univ.filter fun k : Fin (m + 1) => IsPosAltFn (s ∘ k.succAbove)).card := by
      conv_lhs => rw [hfs]
      exact hperm_inv s e
    rw [hcard_eq, posAlt_facet_parity_sorted s (fun i => hno0 (e.symm i)) (rkEquiv_strictMono f hinj)]
    by_cases ha : IsAltFn f
    · have hs := halt_iff.mp ha; simp [ha, hs]
    · have hs : ¬ IsAltFn s := fun h => ha (halt_iff.mpr h); simp [ha, hs]
  · have hnalt : ¬ IsAltFn f := by
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact hinj h
    unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨a, b, hab_abs, hab_ne⟩ := hinj
    have hab_eq : f a = f b := by
      have h0 := hnocomp a b
      omega
    have hsub_ab : (Finset.univ.filter fun k : Fin (m + 1) => IsPosAltFn (f ∘ k.succAbove)) ⊆
        {a, b} := by
      intro k hk
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      obtain ⟨hka, hkb⟩ := hnot
      have hex : ∀ x : Fin (m + 1), x ≠ k → ∃ t : Fin m, k.succAbove t = x := by
        intro x hxk
        by_cases hlt : x < k
        · refine ⟨⟨x.val, by have := k.isLt; omega⟩, ?_⟩
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
        · have hgt : k < x := lt_of_le_of_ne (Fin.not_lt.mp hlt) hxk.symm
          refine ⟨⟨x.val - 1, by have := x.isLt; omega⟩, ?_⟩
          have hle : k ≤ (⟨x.val - 1, by have := x.isLt; omega⟩ : Fin m).castSucc :=
            show k.val ≤ x.val - 1 by omega
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
          exact Fin.ext (show x.val - 1 + 1 = x.val by omega)
      obtain ⟨ta, hta⟩ := hex a (Ne.symm hka)
      obtain ⟨tb, htb⟩ := hex b (Ne.symm hkb)
      have hpos := (Finset.mem_filter.mp hk).2
      have hta_tb : ta = tb := hpos.1 (by simp [Function.comp, hta, htb, hab_abs])
      exact hab_ne (hta ▸ htb ▸ congrArg k.succAbove hta_tb)
    have ha_iff_hb : IsPosAltFn (f ∘ a.succAbove) ↔ IsPosAltFn (f ∘ b.succAbove) := by
      let sw := Equiv.swap a b
      have hf_sw : f ∘ sw = f := by
        funext x
        change f (Equiv.swap a b x) = f x
        by_cases hxa : x = a
        · subst hxa; simp [Equiv.swap_apply_left, hab_eq]
        · by_cases hxb : x = b
          · subst hxb; simp [Equiv.swap_apply_right, hab_eq]
          · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      let toSub : {x : Fin (m + 1) // x ≠ a} ≃ {y : Fin (m + 1) // y ≠ b} :=
        { toFun := fun x => ⟨sw x.1, fun h => x.2 (by
            have := congrArg sw h; simpa [sw] using this)⟩
          invFun := fun y => ⟨sw y.1, fun h => y.2 (by
            have := congrArg sw h; simpa [sw] using this)⟩
          left_inv := fun x => Subtype.ext (by simp [sw])
          right_inv := fun y => Subtype.ext (by simp [sw]) }
      let eab : Fin m ≃ Fin m := (embSub a).trans (toSub.trans (embSub b).symm)
      have heab : (f ∘ b.succAbove) ∘ eab = f ∘ a.succAbove := by
        funext t
        have hval : b.succAbove (eab t) = sw (a.succAbove t) := by
          have hv : ((embSub b) (eab t)).1 = (toSub (embSub a t)).1 := by
            change ((embSub b) ((embSub b).symm (toSub (embSub a t)))).1 = _
            rw [Equiv.apply_symm_apply]
          have hl : ((embSub b) (eab t)).1 = b.succAbove (eab t) := by
            unfold embSub; rw [Equiv.ofBijective_apply]
          have hr : (toSub (embSub a t)).1 = sw (a.succAbove t) := by
            change sw (embSub a t).1 = _; unfold embSub; rw [Equiv.ofBijective_apply]
          exact hl.symm.trans (hv.trans hr)
        change f (b.succAbove (eab t)) = f (a.succAbove t)
        rw [hval]
        exact congrFun hf_sw (a.succAbove t)
      rw [← heab, isPosAltFn_comp_equiv]
    let S_facets := Finset.univ.filter fun k : Fin (m + 1) => IsPosAltFn (f ∘ k.succAbove)
    by_cases hpa : IsPosAltFn (f ∘ a.succAbove)
    · have hpb := ha_iff_hb.mp hpa
      have hS_eq : S_facets = {a, b} := by
        apply Finset.Subset.antisymm hsub_ab
        intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hxb
        · rw [hxa]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpa⟩
        · rw [Finset.mem_singleton.mp hxb]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpb⟩
      change S_facets.card % 2 = if IsAltFn f then 1 else 0
      rw [hS_eq, Finset.card_pair hab_ne]
      simp [hnalt]
    · have hpb : ¬ IsPosAltFn (f ∘ b.succAbove) := fun h => hpa (ha_iff_hb.mpr h)
      have hS_eq : S_facets = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        have hmem := hsub_ab hx
        have hpx := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_insert.mp hmem with hxa | hxb
        · rw [hxa] at hpx; exact hpa hpx
        · rw [Finset.mem_singleton.mp hxb] at hpx; exact hpb hpx
      change S_facets.card % 2 = if IsAltFn f then 1 else 0
      simp [hS_eq, hnalt]

/-! ## Section 3: Centrally Symmetric Triangulation of `[-N, N]^d` (`CubicalSimplex d N`) -/

def signInt (b : Bool) : ℤ := if b then 1 else -1

@[simp]
theorem signInt_not (b : Bool) : signInt (!b) = -signInt b := by
  cases b <;> rfl

abbrev CubicalSimplex (d N : ℕ) :=
  (Fin d → Bool) × (Fin d → Fin N) × Equiv.Perm (Fin d)

def simplexVertex {d N : ℕ} (s : CubicalSimplex d N) (k : Fin (d + 1)) (r : Fin d) : ℤ :=
  signInt (s.1 r) * (((s.2.1 r).val : ℤ) + if (s.2.2.symm r).val < k.val then 1 else 0)

theorem simplexVertex_in_cube {d N : ℕ} (s : CubicalSimplex d N)
    (k : Fin (d + 1)) (r : Fin d) :
    (simplexVertex s k r).natAbs ≤ N := by
  unfold simplexVertex signInt
  have ha : (s.2.1 r).val < N := (s.2.1 r).isLt
  cases s.1 r <;> split_ifs <;> omega

theorem simplexVertex_adj {d N : ℕ} (s : CubicalSimplex d N)
    (k₁ k₂ : Fin (d + 1)) (r : Fin d) :
    (simplexVertex s k₁ r - simplexVertex s k₂ r).natAbs ≤ 1 := by
  unfold simplexVertex signInt
  cases s.1 r <;> split_ifs <;> omega

def rotLeft (d : ℕ) (hd : 1 ≤ d) : Equiv.Perm (Fin d) where
  toFun i := if h : i.val + 1 < d then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩
  invFun i := if i.val = 0 then ⟨d - 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  left_inv i := by
    dsimp only
    by_cases h1 : i.val + 1 < d
    · simp only [h1, ↓reduceDIte]
      have hnz : i.val + 1 ≠ 0 := by omega
      simp only [hnz, ↓reduceIte]
      exact Fin.ext rfl
    · simp only [h1, ↓reduceDIte, ↓reduceIte]
      exact Fin.ext (by have := i.isLt; dsimp; omega)
  right_inv i := by
    dsimp only
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
      have hnot : ¬ (d - 1 + 1 < d) := by omega
      simp only [hnot, ↓reduceDIte]
      exact Fin.ext h0.symm
    · simp only [h0, ↓reduceIte]
      have hlt : i.val - 1 + 1 < d := by have := i.isLt; omega
      simp only [hlt, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)

def rotTail (d : ℕ) (hd : 2 ≤ d) : Equiv.Perm (Fin d) where
  toFun i :=
    if i.val = 0 then i
    else if h : i.val + 1 < d then ⟨i.val + 1, h⟩
    else ⟨1, by omega⟩
  invFun i :=
    if i.val = 0 then i
    else if i.val = 1 then ⟨d - 1, by omega⟩
    else ⟨i.val - 1, by omega⟩
  left_inv i := by
    dsimp only
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : i.val + 1 < d
      · simp only [h1, ↓reduceDIte]
        have hne0 : i.val + 1 ≠ 0 := by omega
        have hne1 : i.val + 1 ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceIte]
        exact Fin.ext rfl
      · simp only [h1, ↓reduceDIte]
        have : (1 : ℕ) ≠ 0 := by decide
        simp only [this, ↓reduceIte]
        exact Fin.ext (by have := i.isLt; dsimp; omega)
  right_inv i := by
    dsimp only
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : i.val = 1
      · simp only [h1, ↓reduceIte]
        have hne0 : d - 1 ≠ 0 := by omega
        have hnot : ¬ (d - 1 + 1 < d) := by omega
        simp only [hne0, ↓reduceIte, hnot, ↓reduceDIte]
        exact Fin.ext h1.symm
      · simp only [h1, ↓reduceIte]
        have hne0 : i.val - 1 ≠ 0 := by omega
        have hlt : i.val - 1 + 1 < d := by have := i.isLt; omega
        simp only [hne0, ↓reduceIte, hlt, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)

/-! ### Facet Involution on `B_d` -/

def isBdryBd {d N : ℕ} (hd : 1 ≤ d) (p : CubicalSimplex d N × Fin (d + 1)) : Prop :=
  p.2.val = 0 ∧ (p.1.2.1 (p.1.2.2 ⟨0, hd⟩)).val + 1 = N

instance {d N : ℕ} (hd : 1 ≤ d) : DecidablePred (@isBdryBd d N hd) := fun p => by
  unfold isBdryBd; infer_instance

def flipBd {d N : ℕ} (hd : 1 ≤ d) (p : CubicalSimplex d N × Fin (d + 1)) :
    CubicalSimplex d N × Fin (d + 1) :=
  let σ := p.1.1
  let a := p.1.2.1
  let π := p.1.2.2
  let k := p.2
  if _hk0 : k.val = 0 then
    let r0 := π ⟨0, hd⟩
    if hlt : (a r0).val + 1 < N then
      let a' : Fin d → Fin N := Function.update a r0 ⟨(a r0).val + 1, hlt⟩
      let π' := (rotLeft d hd).trans π
      ((σ, a', π'), Fin.last d)
    else
      p
  else if hkd : k.val < d then
    let c1 : Fin d := ⟨k.val - 1, by omega⟩
    let c2 : Fin d := ⟨k.val, hkd⟩
    let π' := (Equiv.swap c1 c2).trans π
    ((σ, a, π'), k)
  else
    let rl := π ⟨d - 1, by omega⟩
    if hpos : 0 < (a rl).val then
      let a' : Fin d → Fin N := Function.update a rl ⟨(a rl).val - 1, by omega⟩
      let π' := (rotLeft d hd).symm.trans π
      ((σ, a', π'), ⟨0, by omega⟩)
    else
      let σ' := Function.update σ rl (!σ rl)
      ((σ', a, π), Fin.last d)

private theorem flipBd_props {d N : ℕ} (hd : 1 ≤ d)
    (p : CubicalSimplex d N × Fin (d + 1)) (hnb : ¬ isBdryBd hd p) :
    ¬ isBdryBd hd (flipBd hd p) ∧
    flipBd hd (flipBd hd p) = p ∧
    flipBd hd p ≠ p ∧
    (∀ t : Fin d,
      simplexVertex (flipBd hd p).1 ((flipBd hd p).2.succAbove t) =
      simplexVertex p.1 (p.2.succAbove t)) := by
  rcases p with ⟨⟨σ, a, π⟩, k⟩
  have hnb' : ¬ (k.val = 0 ∧ (a (π ⟨0, hd⟩)).val + 1 = N) := hnb
  by_cases hk0 : k.val = 0
  · have hk_eq0 : k = ⟨0, by omega⟩ := Fin.ext hk0
    let r0 := π ⟨0, hd⟩
    have hlt_raw : (a (π ⟨0, hd⟩)).val + 1 < N := by
      have : (a (π ⟨0, hd⟩)).val < N := (a (π ⟨0, hd⟩)).isLt
      omega
    have hlt : (a r0).val + 1 < N := hlt_raw
    have hfp : flipBd hd ((σ, a, π), k) =
        ((σ, Function.update a r0 ⟨(a r0).val + 1, hlt⟩, (rotLeft d hd).trans π), Fin.last d) := by
      unfold flipBd; simp only [hk0, hlt_raw, ↓reduceDIte]; rfl
    rw [hfp]
    have hnb2 : ¬ isBdryBd hd ((σ, Function.update a r0 ⟨(a r0).val + 1, hlt⟩,
        (rotLeft d hd).trans π), Fin.last d) := by
      unfold isBdryBd; simp [Fin.last]; omega
    have hrl_eq : ((rotLeft d hd).trans π) ⟨d - 1, by omega⟩ = r0 := by
      change π (rotLeft d hd ⟨d - 1, by omega⟩) = π ⟨0, hd⟩
      congr 1
      unfold rotLeft
      have hnot : ¬ (d - 1 + 1 < d) := by omega
      simp [hnot]
    have hinv : flipBd hd ((σ, Function.update a r0 ⟨(a r0).val + 1, hlt⟩,
        (rotLeft d hd).trans π), Fin.last d) = ((σ, a, π), k) := by
      have hne0 : (Fin.last d).val ≠ 0 := by simp [Fin.last]; omega
      have hnlt_d : ¬ ((Fin.last d).val < d) := by simp [Fin.last]
      have hpos' : 0 < (Function.update a r0 ⟨(a r0).val + 1, hlt⟩
          (((rotLeft d hd).trans π) ⟨d - 1, by omega⟩)).val := by
        rw [hrl_eq]; simp
      have hstep : flipBd hd ((σ, Function.update a r0 ⟨(a r0).val + 1, hlt⟩,
          (rotLeft d hd).trans π), Fin.last d) =
          ((σ, Function.update (Function.update a r0 ⟨(a r0).val + 1, hlt⟩)
            (((rotLeft d hd).trans π) ⟨d - 1, by omega⟩)
            ⟨(Function.update a r0 ⟨(a r0).val + 1, hlt⟩
              (((rotLeft d hd).trans π) ⟨d - 1, by omega⟩)).val - 1, by omega⟩,
            (rotLeft d hd).symm.trans ((rotLeft d hd).trans π)), ⟨0, by omega⟩) := by
        unfold flipBd
        simp only [hne0, hnlt_d, hpos', ↓reduceDIte]
      rw [hstep]
      refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) hk_eq0.symm
      · funext r
        dsimp only
        apply Fin.ext
        by_cases hrr : r = r0
        · have hry : r = ((rotLeft d hd).trans π) ⟨d - 1, by omega⟩ := hrr.trans hrl_eq.symm
          rw [hry, Function.update_self]
          dsimp only
          rw [hrl_eq, Function.update_self]
          dsimp only; omega
        · have hry : r ≠ ((rotLeft d hd).trans π) ⟨d - 1, by omega⟩ :=
            fun h => hrr (h.trans hrl_eq)
          rw [Function.update_of_ne hry, Function.update_of_ne hrr]
      · ext x; simp
    have hne : ((σ, Function.update a r0 ⟨(a r0).val + 1, hlt⟩, (rotLeft d hd).trans π),
        Fin.last d) ≠ ((σ, a, π), k) := by
      intro h
      have := congrArg (fun q => q.2.val) h
      simp [Fin.last, hk0] at this
      omega
    refine ⟨hnb2, hinv, hne, fun t => ?_⟩
    funext r
    have hsucc1 : (Fin.last d).succAbove t = t.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (show t.val < d from t.isLt)
    have hsucc2 : k.succAbove t = t.succ := by
      rw [hk_eq0]
      exact Fin.succAbove_of_le_castSucc (⟨0, by omega⟩ : Fin (d + 1)) t (Nat.zero_le t.val)
    rw [hsucc1, hsucc2]
    unfold simplexVertex
    dsimp only
    by_cases hrr : r = r0
    · subst hrr
      have hsym1 : (((rotLeft d hd).trans π).symm r0).val = d - 1 := by
        change ((rotLeft d hd).symm (π.symm (π ⟨0, hd⟩))).val = d - 1
        rw [Equiv.symm_apply_apply]
        unfold rotLeft; simp
      have hsym2 : (π.symm r0).val = 0 := by
        change (π.symm (π ⟨0, hd⟩)).val = 0; rw [Equiv.symm_apply_apply]
      simp only [Function.update_self, hsym1, hsym2]
      have hc1 : ¬ (d - 1 < t.castSucc.val) := by have := t.isLt; simp; omega
      have hc2 : 0 < t.succ.val := Nat.succ_pos _
      simp only [hc1, hc2, ↓reduceIte]
      push_cast
      ring
    · have hsym_ne0 : (π.symm r).val ≠ 0 := by
        intro h0
        apply hrr
        have hsym_eq : π.symm r = ⟨0, hd⟩ := Fin.ext h0
        exact (π.apply_symm_apply r).symm.trans (congrArg π hsym_eq)
      have hsym1 : (((rotLeft d hd).trans π).symm r).val = (π.symm r).val - 1 := by
        change ((rotLeft d hd).symm (π.symm r)).val = (π.symm r).val - 1
        unfold rotLeft; simp [hsym_ne0]
      simp only [Function.update_of_ne hrr, hsym1]
      have hiff : ((π.symm r).val - 1 < t.val) ↔ ((π.symm r).val < t.val + 1) := by omega
      by_cases hc : (π.symm r).val < t.val + 1
      · have hc' : (π.symm r).val - 1 < t.castSucc.val := hiff.mpr hc
        have hc2 : (π.symm r).val < t.succ.val := hc
        simp only [hc', hc2, ↓reduceIte]
      · have hc' : ¬ ((π.symm r).val - 1 < t.castSucc.val) := fun h => hc (hiff.mp h)
        have hc2 : ¬ ((π.symm r).val < t.succ.val) := hc
        simp only [hc', hc2, ↓reduceIte]
  · by_cases hkd : k.val < d
    · let c1 : Fin d := ⟨k.val - 1, by omega⟩
      let c2 : Fin d := ⟨k.val, hkd⟩
      have hc12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c1, c2] at this; omega
      have hfp : flipBd hd ((σ, a, π), k) = ((σ, a, (Equiv.swap c1 c2).trans π), k) := by
        unfold flipBd; simp only [hk0, hkd, ↓reduceDIte]; rfl
      rw [hfp]
      have hnb2 : ¬ isBdryBd hd ((σ, a, (Equiv.swap c1 c2).trans π), k) := by
        unfold isBdryBd; simp [hk0]
      have hinv : flipBd hd ((σ, a, (Equiv.swap c1 c2).trans π), k) = ((σ, a, π), k) := by
        have hstep : flipBd hd ((σ, a, (Equiv.swap c1 c2).trans π), k) =
            ((σ, a, (Equiv.swap c1 c2).trans ((Equiv.swap c1 c2).trans π)), k) := by
          unfold flipBd; simp only [hk0, hkd, ↓reduceDIte]; rfl
        rw [hstep]
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
        ext x; simp [c1, c2]
      have hne : ((σ, a, (Equiv.swap c1 c2).trans π), k) ≠ ((σ, a, π), k) := by
        intro h
        have hπ : (Equiv.swap c1 c2).trans π = π := congrArg (fun q => q.1.2.2) h
        have happ := congrArg (fun f : Equiv.Perm (Fin d) => π.symm (f c1)) hπ
        simp [Equiv.swap_apply_left] at happ
        exact hc12 happ.symm
      refine ⟨hnb2, hinv, hne, fun t => ?_⟩
      funext r
      unfold simplexVertex
      dsimp only
      have hval_ne : (k.succAbove t).val ≠ k.val :=
        fun h => Fin.succAbove_ne k t (Fin.ext h)
      have hsw_lt : (((Equiv.swap c1 c2).trans π).symm r).val < (k.succAbove t).val ↔
          (π.symm r).val < (k.succAbove t).val := by
        change (Equiv.swap c1 c2 (π.symm r)).val < (k.succAbove t).val ↔ _
        by_cases h1 : π.symm r = c1
        · rw [h1, Equiv.swap_apply_left]; simp [c1, c2]; omega
        · by_cases h2 : π.symm r = c2
          · rw [h2, Equiv.swap_apply_right]; simp [c1, c2]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      by_cases hlt_t : (π.symm r).val < (k.succAbove t).val
      · have hlt_t' := hsw_lt.mpr hlt_t
        simp only [hlt_t', hlt_t, ↓reduceIte]
      · have hlt_t' : ¬ (((Equiv.swap c1 c2).trans π).symm r).val < (k.succAbove t).val :=
          fun h => hlt_t (hsw_lt.mp h)
        simp only [hlt_t', hlt_t, ↓reduceIte]
    · have hk_last : k = Fin.last d := Fin.ext (by have := k.isLt; simp [Fin.last]; omega)
      let rl := π ⟨d - 1, by omega⟩
      by_cases hpos : 0 < (a (π ⟨d - 1, by omega⟩)).val
      · have hpos_rl : 0 < (a rl).val := hpos
        have hfp : flipBd hd ((σ, a, π), k) =
            ((σ, Function.update a rl ⟨(a rl).val - 1, by omega⟩,
              (rotLeft d hd).symm.trans π), ⟨0, by omega⟩) := by
          unfold flipBd; simp only [hk0, hkd, hpos, ↓reduceDIte]; rfl
        rw [hfp]
        have hr0_eq : ((rotLeft d hd).symm.trans π) ⟨0, hd⟩ = rl := rfl
        have hlt_back : (Function.update a rl ⟨(a rl).val - 1, by omega⟩
            (((rotLeft d hd).symm.trans π) ⟨0, hd⟩)).val + 1 < N := by
          rw [hr0_eq]; simp; have := (a rl).isLt; omega
        have hnb2 : ¬ isBdryBd hd ((σ, Function.update a rl ⟨(a rl).val - 1, by omega⟩,
            (rotLeft d hd).symm.trans π), ⟨0, by omega⟩) := by
          unfold isBdryBd; dsimp only; omega
        have hinv : flipBd hd ((σ, Function.update a rl ⟨(a rl).val - 1, by omega⟩,
            (rotLeft d hd).symm.trans π), ⟨0, by omega⟩) = ((σ, a, π), k) := by
          have hstep : flipBd hd ((σ, Function.update a rl ⟨(a rl).val - 1, by omega⟩,
              (rotLeft d hd).symm.trans π), ⟨0, by omega⟩) =
              ((σ, Function.update (Function.update a rl ⟨(a rl).val - 1, by omega⟩)
                (((rotLeft d hd).symm.trans π) ⟨0, hd⟩)
                ⟨(Function.update a rl ⟨(a rl).val - 1, by omega⟩
                  (((rotLeft d hd).symm.trans π) ⟨0, hd⟩)).val + 1, hlt_back⟩,
                (rotLeft d hd).trans ((rotLeft d hd).symm.trans π)), Fin.last d) := by
            unfold flipBd
            simp only [hlt_back, ↓reduceDIte]
          rw [hstep]
          refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) hk_last.symm
          · funext r
            dsimp only
            apply Fin.ext
            by_cases hrr : r = rl
            · have hry : r = ((rotLeft d hd).symm.trans π) ⟨0, hd⟩ := hrr.trans hr0_eq.symm
              rw [hry, Function.update_self]
              dsimp only
              rw [hr0_eq, Function.update_self]
              dsimp only; omega
            · have hry : r ≠ ((rotLeft d hd).symm.trans π) ⟨0, hd⟩ :=
                fun h => hrr (h.trans hr0_eq)
              rw [Function.update_of_ne hry, Function.update_of_ne hrr]
          · ext x; simp
        have hne : ((σ, Function.update a rl ⟨(a rl).val - 1, by omega⟩,
            (rotLeft d hd).symm.trans π), (⟨0, by omega⟩ : Fin (d + 1))) ≠ ((σ, a, π), k) := by
          intro h
          have := congrArg (fun q => q.2.val) h
          simp at this
          exact hk0 this.symm
        refine ⟨hnb2, hinv, hne, fun t => ?_⟩
        funext r
        have hsucc1 : (⟨0, by omega⟩ : Fin (d + 1)).succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc (⟨0, by omega⟩ : Fin (d + 1)) t (Nat.zero_le t.val)
        have hsucc2 : k.succAbove t = t.castSucc := by
          rw [hk_last]; exact Fin.succAbove_of_castSucc_lt _ _ t.isLt
        rw [hsucc1, hsucc2]
        unfold simplexVertex
        dsimp only
        by_cases hrr : r = rl
        · subst hrr
          have hsym1 : (((rotLeft d hd).symm.trans π).symm rl).val = 0 := by
            change (rotLeft d hd (π.symm (π ⟨d - 1, by omega⟩))).val = 0
            rw [Equiv.symm_apply_apply]
            unfold rotLeft
            have hnot : ¬ (d - 1 + 1 < d) := by omega
            simp [hnot]
          have hsym2 : (π.symm rl).val = d - 1 := by
            change (π.symm (π ⟨d - 1, by omega⟩)).val = d - 1
            rw [Equiv.symm_apply_apply]
          simp only [Function.update_self, hsym1, hsym2]
          have hc1 : 0 < t.succ.val := Nat.succ_pos _
          have hc2 : ¬ (d - 1 < t.castSucc.val) := by have := t.isLt; simp; omega
          simp only [hc1, hc2, ↓reduceIte]
          have : (((a rl).val - 1 : ℕ) : ℤ) + 1 = ((a rl).val : ℤ) := by omega
          rw [this]; ring
        · have hsym_lt : (π.symm r).val + 1 < d := by
            have := (π.symm r).isLt
            have hne_d1 : (π.symm r).val ≠ d - 1 := by
              intro h
              apply hrr
              have hsym_eq : π.symm r = ⟨d - 1, by omega⟩ := Fin.ext h
              exact (π.apply_symm_apply r).symm.trans (congrArg π hsym_eq)
            omega
          have hsym1 : (((rotLeft d hd).symm.trans π).symm r).val = (π.symm r).val + 1 := by
            change (rotLeft d hd (π.symm r)).val = (π.symm r).val + 1
            unfold rotLeft; simp [hsym_lt]
          simp only [Function.update_of_ne hrr, hsym1]
          have hiff : ((π.symm r).val + 1 < t.val + 1) ↔ ((π.symm r).val < t.val) := by omega
          by_cases hc : (π.symm r).val < t.val
          · have hc1 : (π.symm r).val + 1 < t.succ.val := hiff.mpr hc
            have hc2 : (π.symm r).val < t.castSucc.val := hc
            simp only [hc1, hc2, ↓reduceIte]
          · have hc1 : ¬ ((π.symm r).val + 1 < t.succ.val) := fun h => hc (hiff.mp h)
            have hc2 : ¬ ((π.symm r).val < t.castSucc.val) := hc
            simp only [hc1, hc2, ↓reduceIte]
      · have ha0 : (a rl).val = 0 := by change ¬ (0 < (a rl).val) at hpos; omega
        have hfp : flipBd hd ((σ, a, π), k) =
            ((Function.update σ rl (!σ rl), a, π), Fin.last d) := by
          unfold flipBd; simp only [hk0, hkd, hpos, ↓reduceDIte]; rfl
        rw [hfp]
        have hnb2 : ¬ isBdryBd hd ((Function.update σ rl (!σ rl), a, π), Fin.last d) := by
          unfold isBdryBd; simp [Fin.last]; omega
        have hinv : flipBd hd ((Function.update σ rl (!σ rl), a, π), Fin.last d) =
            ((σ, a, π), k) := by
          have hne0 : (Fin.last d).val ≠ 0 := by simp [Fin.last]; omega
          have hnlt_d : ¬ ((Fin.last d).val < d) := by simp [Fin.last]
          have hstep : flipBd hd ((Function.update σ rl (!σ rl), a, π), Fin.last d) =
              ((Function.update (Function.update σ rl (!σ rl)) rl
                (!Function.update σ rl (!σ rl) rl), a, π), Fin.last d) := by
            unfold flipBd
            simp only [hne0, hnlt_d, hpos, ↓reduceDIte]; rfl
          rw [hstep]
          refine Prod.ext (Prod.ext ?_ rfl) hk_last.symm
          funext r
          by_cases hrr : r = rl
          · subst hrr; simp
          · simp [hrr]
        have hne : ((Function.update σ rl (!σ rl), a, π), Fin.last d) ≠ ((σ, a, π), k) := by
          intro h
          have hσ := congrArg (fun q => q.1.1 rl) h
          dsimp only at hσ
          rw [Function.update_self] at hσ
          cases σ rl <;> simp at hσ
        refine ⟨hnb2, hinv, hne, fun t => ?_⟩
        funext r
        have hsucc1 : (Fin.last d).succAbove t = t.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ t.isLt
        have hsucc2 : k.succAbove t = t.castSucc := by rw [hk_last]; exact hsucc1
        rw [hsucc1, hsucc2]
        unfold simplexVertex
        dsimp only
        by_cases hrr : r = rl
        · subst hrr
          have hsym2 : (π.symm rl).val = d - 1 := by
            change (π.symm (π ⟨d - 1, by omega⟩)).val = d - 1; rw [Equiv.symm_apply_apply]
          have hc : ¬ (d - 1 < t.castSucc.val) := by have := t.isLt; simp; omega
          rw [Function.update_self, hsym2, ha0]
          simp only [hc, ↓reduceIte]
          simp
        · simp [Function.update_of_ne hrr]

/-! ### Facet Involution on Upper Hemisphere `H_d^+` (ambient dimension `d + 1`, `d ≥ 1`) -/

def isHemiSimplex {d N : ℕ} (hd : 1 ≤ d) (s : CubicalSimplex d N) : Prop :=
  (s.2.1 (s.2.2 ⟨0, hd⟩)).val + 1 = N ∧ s.1 ⟨d - 1, by omega⟩ = true

instance {d N : ℕ} (hd : 1 ≤ d) : DecidablePred (@isHemiSimplex d N hd) := fun s => by
  unfold isHemiSimplex; infer_instance

def hemiVertex {d N : ℕ} (s : CubicalSimplex d N) (i : Fin d) : Fin d → ℤ :=
  simplexVertex s i.succ

def isBdryHemi {d N : ℕ} (p : CubicalSimplex (d + 1) N × Fin (d + 1)) : Prop :=
  p.2.val = d ∧ p.1.2.2 (Fin.last d) = Fin.last d ∧ (p.1.2.1 (Fin.last d)).val = 0

instance {d N : ℕ} : DecidablePred (@isBdryHemi d N) := fun p => by
  unfold isBdryHemi; infer_instance

def flipHemi {d N : ℕ} (hd : 1 ≤ d) (p : CubicalSimplex (d + 1) N × Fin (d + 1)) :
    CubicalSimplex (d + 1) N × Fin (d + 1) :=
  let σ := p.1.1
  let a := p.1.2.1
  let π := p.1.2.2
  let j := p.2
  if _hj0 : j.val = 0 then
    let r1 := π ⟨1, by omega⟩
    if hlt : (a r1).val + 1 < N then
      let a' := Function.update a r1 ⟨(a r1).val + 1, hlt⟩
      let π' := (rotTail (d + 1) (by omega)).trans π
      ((σ, a', π'), Fin.last d)
    else
      let π' := (Equiv.swap (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) ⟨1, by omega⟩).trans π
      ((σ, a, π'), ⟨0, Nat.zero_lt_succ d⟩)
  else if hjd : j.val < d then
    let c1 : Fin (d + 1) := ⟨j.val, by omega⟩
    let c2 : Fin (d + 1) := ⟨j.val + 1, by omega⟩
    let π' := (Equiv.swap c1 c2).trans π
    ((σ, a, π'), j)
  else
    let rl := π (Fin.last d)
    if hpos : 0 < (a rl).val then
      let a' := Function.update a rl ⟨(a rl).val - 1, by omega⟩
      let π' := (rotTail (d + 1) (by omega)).symm.trans π
      ((σ, a', π'), ⟨0, Nat.zero_lt_succ d⟩)
    else
      let σ' := Function.update σ rl (!σ rl)
      ((σ', a, π), Fin.last d)

private theorem flipHemi_props {d N : ℕ} (hd : 1 ≤ d)
    (p : CubicalSimplex (d + 1) N × Fin (d + 1))
    (hH : isHemiSimplex (Nat.succ_pos d) p.1) (hnb : ¬ isBdryHemi p) :
    isHemiSimplex (Nat.succ_pos d) (flipHemi hd p).1 ∧
    ¬ isBdryHemi (flipHemi hd p) ∧
    flipHemi hd (flipHemi hd p) = p ∧
    flipHemi hd p ≠ p ∧
    (∀ t : Fin d,
      hemiVertex (flipHemi hd p).1 ((flipHemi hd p).2.succAbove t) =
      hemiVertex p.1 (p.2.succAbove t)) := by
  rcases p with ⟨⟨σ, a, π⟩, j⟩
  obtain ⟨ha_r0, hσ_last⟩ := hH
  dsimp only at ha_r0 hσ_last
  have hd2 : 2 ≤ d + 1 := by omega
  by_cases hj0 : j.val = 0
  · have hj_eq0 : j = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hj0
    let r1 := π ⟨1, by omega⟩
    by_cases hlt : (a (π ⟨1, by omega⟩)).val + 1 < N
    · have hlt_r1 : (a r1).val + 1 < N := hlt
      have hfp : flipHemi hd ((σ, a, π), j) =
          ((σ, Function.update a r1 ⟨(a r1).val + 1, hlt_r1⟩, (rotTail (d + 1) hd2).trans π),
           Fin.last d) := by
        unfold flipHemi; simp only [hj0, hlt, ↓reduceDIte]; rfl
      rw [hfp]
      have hr0_same : ((rotTail (d + 1) hd2).trans π) ⟨0, Nat.zero_lt_succ d⟩ =
          π ⟨0, Nat.zero_lt_succ d⟩ := rfl
      have hr1_ne_r0 : r1 ≠ π ⟨0, Nat.zero_lt_succ d⟩ := fun h => by
        have := π.injective h; simp [Fin.ext_iff] at this
      have hH2 : isHemiSimplex (Nat.succ_pos d)
          (σ, Function.update a r1 ⟨(a r1).val + 1, hlt_r1⟩, (rotTail (d + 1) hd2).trans π) := by
        unfold isHemiSimplex; dsimp only
        rw [hr0_same, Function.update_of_ne hr1_ne_r0.symm]
        exact ⟨ha_r0, hσ_last⟩
      have hrl_eq : ((rotTail (d + 1) hd2).trans π) (Fin.last d) = r1 := by
        change π (rotTail (d + 1) hd2 (Fin.last d)) = π ⟨1, by omega⟩
        congr 1
        apply Fin.ext
        unfold rotTail; simp only [Equiv.coe_fn_mk]
        split_ifs with h1 h2
        · exfalso; simp [Fin.last] at h1; omega
        · exfalso; simp [Fin.last] at h2
        · rfl
      have hnb2 : ¬ isBdryHemi
          ((σ, Function.update a r1 ⟨(a r1).val + 1, hlt_r1⟩, (rotTail (d + 1) hd2).trans π),
           Fin.last d) := by
        unfold isBdryHemi; dsimp only
        rintro ⟨_, hrl_d1, ha_d1⟩
        rw [hrl_eq] at hrl_d1
        rw [← hrl_d1, Function.update_self] at ha_d1
        dsimp only at ha_d1; omega
      have hinv : flipHemi hd
          ((σ, Function.update a r1 ⟨(a r1).val + 1, hlt_r1⟩, (rotTail (d + 1) hd2).trans π),
           Fin.last d) = ((σ, a, π), j) := by
        have hne0 : (Fin.last d).val ≠ 0 := by simp [Fin.last]; omega
        have hnlt : ¬ ((Fin.last d).val < d) := by simp [Fin.last]
        have hpos' : 0 < (Function.update a r1 ⟨(a r1).val + 1, hlt_r1⟩
            (((rotTail (d + 1) hd2).trans π) (Fin.last d))).val := by
          rw [hrl_eq]; simp
        have hstep : flipHemi hd
            ((σ, Function.update a r1 ⟨(a r1).val + 1, hlt_r1⟩, (rotTail (d + 1) hd2).trans π),
             Fin.last d) =
            ((σ, Function.update (Function.update a r1 ⟨(a r1).val + 1, hlt_r1⟩)
              (((rotTail (d + 1) hd2).trans π) (Fin.last d))
              ⟨(Function.update a r1 ⟨(a r1).val + 1, hlt_r1⟩
                (((rotTail (d + 1) hd2).trans π) (Fin.last d))).val - 1, by omega⟩,
              (rotTail (d + 1) hd2).symm.trans ((rotTail (d + 1) hd2).trans π)),
             ⟨0, Nat.zero_lt_succ d⟩) := by
          unfold flipHemi
          simp only [hne0, hnlt, hpos', ↓reduceDIte]
        rw [hstep]
        refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) hj_eq0.symm
        · funext r
          dsimp only
          apply Fin.ext
          by_cases hrr : r = r1
          · have hry : r = ((rotTail (d + 1) hd2).trans π) (Fin.last d) := hrr.trans hrl_eq.symm
            rw [hry, Function.update_self]
            dsimp only
            rw [hrl_eq, Function.update_self]
            dsimp only; omega
          · have hry : r ≠ ((rotTail (d + 1) hd2).trans π) (Fin.last d) :=
              fun h => hrr (h.trans hrl_eq)
            rw [Function.update_of_ne hry, Function.update_of_ne hrr]
        · ext x; simp
      have hne : ((σ, Function.update a r1 ⟨(a r1).val + 1, hlt_r1⟩, (rotTail (d + 1) hd2).trans π),
          Fin.last d) ≠ ((σ, a, π), j) := by
        intro h
        have := congrArg (fun q => q.2.val) h
        simp [Fin.last, hj0] at this; omega
      refine ⟨hH2, hnb2, hinv, hne, fun t => ?_⟩
      funext r
      have hsucc1 : (Fin.last d).succAbove t = t.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ t.isLt
      have hsucc2 : j.succAbove t = t.succ := by
        rw [hj_eq0]
        exact Fin.succAbove_of_le_castSucc (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) t (Nat.zero_le t.val)
      rw [hsucc1, hsucc2]
      unfold hemiVertex simplexVertex
      dsimp only
      by_cases hrr : r = r1
      · subst hrr
        have hsym1 : (((rotTail (d + 1) hd2).trans π).symm r1).val = d := by
          change ((rotTail (d + 1) hd2).symm (π.symm (π ⟨1, by omega⟩))).val = d
          rw [Equiv.symm_apply_apply]; unfold rotTail; simp
        have hsym2 : (π.symm r1).val = 1 := by
          change (π.symm (π ⟨1, by omega⟩)).val = 1; rw [Equiv.symm_apply_apply]
        simp only [Function.update_self, hsym1, hsym2]
        have hc1 : ¬ (d < t.castSucc.succ.val) := by
          have := t.isLt; change ¬ (d < t.val + 1); omega
        have hc2 : 1 < t.succ.succ.val := by change 1 < t.val + 2; omega
        simp only [hc1, hc2, ↓reduceIte]
        push_cast; ring
      · by_cases hr0 : r = π ⟨0, Nat.zero_lt_succ d⟩
        · subst hr0
          have hsym1 : (((rotTail (d + 1) hd2).trans π).symm (π ⟨0, Nat.zero_lt_succ d⟩)).val = 0 := by
            change ((rotTail (d + 1) hd2).symm (π.symm (π ⟨0, Nat.zero_lt_succ d⟩))).val = 0
            rw [Equiv.symm_apply_apply]; unfold rotTail; simp
          have hsym2 : (π.symm (π ⟨0, Nat.zero_lt_succ d⟩)).val = 0 := by
            rw [Equiv.symm_apply_apply]
          simp only [Function.update_of_ne hrr, hsym1, hsym2]
          have hc1 : 0 < t.castSucc.succ.val := Nat.succ_pos _
          have hc2 : 0 < t.succ.succ.val := Nat.succ_pos _
          simp only [hc1, hc2, ↓reduceIte]
        · have hge2 : 2 ≤ (π.symm r).val := by
            have hne0 : (π.symm r).val ≠ 0 := fun h => hr0 (by
              have hsym_eq : π.symm r = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext h
              exact (π.apply_symm_apply r).symm.trans (congrArg π hsym_eq))
            have hne1 : (π.symm r).val ≠ 1 := fun h => hrr (by
              have hsym_eq : π.symm r = ⟨1, by omega⟩ := Fin.ext h
              exact (π.apply_symm_apply r).symm.trans (congrArg π hsym_eq))
            omega
          have hsym1 : (((rotTail (d + 1) hd2).trans π).symm r).val = (π.symm r).val - 1 := by
            change ((rotTail (d + 1) hd2).symm (π.symm r)).val = (π.symm r).val - 1
            unfold rotTail; simp only [Equiv.coe_fn_symm_mk]
            split_ifs <;> first | rfl | omega
          simp only [Function.update_of_ne hrr, hsym1]
          have hiff : ((π.symm r).val - 1 < t.val + 1) ↔ ((π.symm r).val < t.val + 2) := by omega
          by_cases hc : (π.symm r).val < t.val + 2
          · have hc1 : (π.symm r).val - 1 < t.castSucc.succ.val := hiff.mpr hc
            have hc2 : (π.symm r).val < t.succ.succ.val := hc
            simp only [hc1, hc2, ↓reduceIte]
          · have hc1 : ¬ ((π.symm r).val - 1 < t.castSucc.succ.val) := fun h => hc (hiff.mp h)
            have hc2 : ¬ ((π.symm r).val < t.succ.succ.val) := hc
            simp only [hc1, hc2, ↓reduceIte]
    · have ha_r1 : (a r1).val + 1 = N := by
        change ¬ ((a r1).val + 1 < N) at hlt
        have := (a r1).isLt; omega
      let sw01 := Equiv.swap (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) ⟨1, by omega⟩
      have hfp : flipHemi hd ((σ, a, π), j) =
          ((σ, a, sw01.trans π), ⟨0, Nat.zero_lt_succ d⟩) := by
        unfold flipHemi; simp only [hj0, hlt, ↓reduceDIte]; rfl
      rw [hfp]
      have hH2 : isHemiSimplex (Nat.succ_pos d) (σ, a, sw01.trans π) := by
        unfold isHemiSimplex; dsimp only
        have hsw0 : (sw01.trans π) ⟨0, Nat.succ_pos d⟩ = r1 := by
          change π (Equiv.swap ⟨0, Nat.zero_lt_succ d⟩ ⟨1, by omega⟩ ⟨0, Nat.zero_lt_succ d⟩) =
            π ⟨1, by omega⟩
          rw [Equiv.swap_apply_left]
        rw [hsw0]
        exact ⟨ha_r1, hσ_last⟩
      have hnb2 : ¬ isBdryHemi ((σ, a, sw01.trans π), ⟨0, Nat.zero_lt_succ d⟩) := by
        unfold isBdryHemi; dsimp only; omega
      have hsw1 : (sw01.trans π) ⟨1, by omega⟩ = π ⟨0, Nat.zero_lt_succ d⟩ := by
        change π (Equiv.swap ⟨0, Nat.zero_lt_succ d⟩ ⟨1, by omega⟩ ⟨1, by omega⟩) =
          π ⟨0, Nat.zero_lt_succ d⟩
        rw [Equiv.swap_apply_right]
      have hnlt2 : ¬ ((a ((sw01.trans π) ⟨1, by omega⟩)).val + 1 < N) := by
        rw [hsw1]; change ¬ ((a (π ⟨0, Nat.succ_pos d⟩)).val + 1 < N); omega
      have hinv : flipHemi hd ((σ, a, sw01.trans π), ⟨0, Nat.zero_lt_succ d⟩) =
          ((σ, a, π), j) := by
        have hstep : flipHemi hd ((σ, a, sw01.trans π), ⟨0, Nat.zero_lt_succ d⟩) =
            ((σ, a, sw01.trans (sw01.trans π)), ⟨0, Nat.zero_lt_succ d⟩) := by
          unfold flipHemi
          simp only [hnlt2, ↓reduceDIte]; rfl
        rw [hstep]
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) hj_eq0.symm
        ext x; simp [sw01]
      have hne : ((σ, a, sw01.trans π), (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))) ≠
          ((σ, a, π), j) := by
        intro h
        have hπ : sw01.trans π = π := congrArg (fun q => q.1.2.2) h
        have happ := congrArg
          (fun f : Equiv.Perm (Fin (d + 1)) => π.symm (f ⟨0, Nat.zero_lt_succ d⟩)) hπ
        simp [sw01, Equiv.swap_apply_left, Fin.ext_iff] at happ
      refine ⟨hH2, hnb2, hinv, hne, fun t => ?_⟩
      funext r
      have hsucc1 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).succAbove t = t.succ :=
        Fin.succAbove_of_le_castSucc (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) t (Nat.zero_le t.val)
      have hsucc2 : j.succAbove t = t.succ := by rw [hj_eq0]; exact hsucc1
      rw [hsucc1, hsucc2]
      unfold hemiVertex simplexVertex
      dsimp only
      have hge2_step : 2 ≤ t.succ.succ.val := by change 2 ≤ t.val + 2; omega
      have hiff : ((sw01.trans π).symm r).val < t.succ.succ.val ↔
          (π.symm r).val < t.succ.succ.val := by
        change (sw01 (π.symm r)).val < t.succ.succ.val ↔ _
        by_cases h0 : π.symm r = ⟨0, Nat.zero_lt_succ d⟩
        · rw [h0]; simp [sw01, Equiv.swap_apply_left]
        · by_cases h1 : π.symm r = ⟨1, by omega⟩
          · rw [h1]; simp [sw01, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      by_cases hc : (π.symm r).val < t.succ.succ.val
      · have hc' := hiff.mpr hc; simp only [hc', hc, ↓reduceIte]
      · have hc' : ¬ ((sw01.trans π).symm r).val < t.succ.succ.val := fun h => hc (hiff.mp h)
        simp only [hc', hc, ↓reduceIte]
  · by_cases hjd : j.val < d
    · let c1 : Fin (d + 1) := ⟨j.val, by omega⟩
      let c2 : Fin (d + 1) := ⟨j.val + 1, by omega⟩
      have hc12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c1, c2] at this
      have hc1_ne0 : (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) ≠ c1 :=
        fun h => hj0 (congrArg Fin.val h).symm
      have hc2_ne0 : (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) ≠ c2 := fun h => by
        have := congrArg Fin.val h; simp [c2] at this
      have hfp : flipHemi hd ((σ, a, π), j) = ((σ, a, (Equiv.swap c1 c2).trans π), j) := by
        unfold flipHemi; simp only [hj0, hjd, ↓reduceDIte]; rfl
      rw [hfp]
      have hsw0 : ((Equiv.swap c1 c2).trans π) ⟨0, Nat.succ_pos d⟩ = π ⟨0, Nat.succ_pos d⟩ := by
        change π (Equiv.swap c1 c2 ⟨0, Nat.succ_pos d⟩) = π ⟨0, Nat.succ_pos d⟩
        rw [Equiv.swap_apply_of_ne_of_ne hc1_ne0 hc2_ne0]
      have hH2 : isHemiSimplex (Nat.succ_pos d) (σ, a, (Equiv.swap c1 c2).trans π) := by
        unfold isHemiSimplex; dsimp only; rw [hsw0]; exact ⟨ha_r0, hσ_last⟩
      have hnb2 : ¬ isBdryHemi ((σ, a, (Equiv.swap c1 c2).trans π), j) := by
        unfold isBdryHemi; dsimp only; omega
      have hinv : flipHemi hd ((σ, a, (Equiv.swap c1 c2).trans π), j) = ((σ, a, π), j) := by
        have hstep : flipHemi hd ((σ, a, (Equiv.swap c1 c2).trans π), j) =
            ((σ, a, (Equiv.swap c1 c2).trans ((Equiv.swap c1 c2).trans π)), j) := by
          unfold flipHemi; simp only [hj0, hjd, ↓reduceDIte]; rfl
        rw [hstep]
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
        ext x; simp [c1, c2]
      have hne : ((σ, a, (Equiv.swap c1 c2).trans π), j) ≠ ((σ, a, π), j) := by
        intro h
        have hπ : (Equiv.swap c1 c2).trans π = π := congrArg (fun q => q.1.2.2) h
        have happ := congrArg (fun f : Equiv.Perm (Fin (d + 1)) => π.symm (f c1)) hπ
        simp [Equiv.swap_apply_left] at happ
        exact hc12 happ.symm
      refine ⟨hH2, hnb2, hinv, hne, fun t => ?_⟩
      funext r
      unfold hemiVertex simplexVertex
      dsimp only
      have hval_ne : (j.succAbove t).val ≠ j.val :=
        fun h => Fin.succAbove_ne j t (Fin.ext h)
      have hiff : (((Equiv.swap c1 c2).trans π).symm r).val < (j.succAbove t).succ.val ↔
          (π.symm r).val < (j.succAbove t).succ.val := by
        change (Equiv.swap c1 c2 (π.symm r)).val < (j.succAbove t).val + 1 ↔
          (π.symm r).val < (j.succAbove t).val + 1
        by_cases h1 : π.symm r = c1
        · rw [h1, Equiv.swap_apply_left]; simp [c1, c2]; omega
        · by_cases h2 : π.symm r = c2
          · rw [h2, Equiv.swap_apply_right]; simp [c1, c2]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      by_cases hc : (π.symm r).val < (j.succAbove t).succ.val
      · have hc' := hiff.mpr hc; simp only [hc', hc, ↓reduceIte]
      · have hc' : ¬ (((Equiv.swap c1 c2).trans π).symm r).val < (j.succAbove t).succ.val :=
          fun h => hc (hiff.mp h)
        simp only [hc', hc, ↓reduceIte]
    · have hj_last : j = Fin.last d := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
      let rl := π (Fin.last d)
      by_cases hpos : 0 < (a (π (Fin.last d))).val
      · have hpos_rl : 0 < (a rl).val := hpos
        have hfp : flipHemi hd ((σ, a, π), j) =
            ((σ, Function.update a rl ⟨(a rl).val - 1, by omega⟩,
              (rotTail (d + 1) hd2).symm.trans π), ⟨0, Nat.zero_lt_succ d⟩) := by
          unfold flipHemi; simp only [hj0, hjd, hpos, ↓reduceDIte]; rfl
        rw [hfp]
        have hr0_same : ((rotTail (d + 1) hd2).symm.trans π) ⟨0, Nat.succ_pos d⟩ =
            π ⟨0, Nat.succ_pos d⟩ := rfl
        have hrl_ne_r0 : rl ≠ π ⟨0, Nat.succ_pos d⟩ := fun h => by
          have := π.injective h; simp [Fin.ext_iff, Fin.last] at this; omega
        have hH2 : isHemiSimplex (Nat.succ_pos d)
            (σ, Function.update a rl ⟨(a rl).val - 1, by omega⟩,
             (rotTail (d + 1) hd2).symm.trans π) := by
          unfold isHemiSimplex; dsimp only
          rw [hr0_same, Function.update_of_ne hrl_ne_r0.symm]
          exact ⟨ha_r0, hσ_last⟩
        have hnb2 : ¬ isBdryHemi
            ((σ, Function.update a rl ⟨(a rl).val - 1, by omega⟩,
              (rotTail (d + 1) hd2).symm.trans π), ⟨0, Nat.zero_lt_succ d⟩) := by
          unfold isBdryHemi; dsimp only; omega
        have hr1_eq : ((rotTail (d + 1) hd2).symm.trans π) ⟨1, by omega⟩ = rl := rfl
        have hlt_back : (Function.update a rl ⟨(a rl).val - 1, by omega⟩
            (((rotTail (d + 1) hd2).symm.trans π) ⟨1, by omega⟩)).val + 1 < N := by
          rw [hr1_eq]; simp; have := (a rl).isLt; omega
        have hinv : flipHemi hd
            ((σ, Function.update a rl ⟨(a rl).val - 1, by omega⟩,
              (rotTail (d + 1) hd2).symm.trans π), ⟨0, Nat.zero_lt_succ d⟩) =
            ((σ, a, π), j) := by
          have hstep : flipHemi hd
              ((σ, Function.update a rl ⟨(a rl).val - 1, by omega⟩,
                (rotTail (d + 1) hd2).symm.trans π), ⟨0, Nat.zero_lt_succ d⟩) =
              ((σ, Function.update (Function.update a rl ⟨(a rl).val - 1, by omega⟩)
                (((rotTail (d + 1) hd2).symm.trans π) ⟨1, by omega⟩)
                ⟨(Function.update a rl ⟨(a rl).val - 1, by omega⟩
                  (((rotTail (d + 1) hd2).symm.trans π) ⟨1, by omega⟩)).val + 1, hlt_back⟩,
                (rotTail (d + 1) hd2).trans ((rotTail (d + 1) hd2).symm.trans π)),
               Fin.last d) := by
            unfold flipHemi
            simp only [hlt_back, ↓reduceDIte]
          rw [hstep]
          refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) hj_last.symm
          · funext r
            dsimp only
            apply Fin.ext
            by_cases hrr : r = rl
            · have hry : r = ((rotTail (d + 1) hd2).symm.trans π) ⟨1, by omega⟩ :=
                hrr.trans hr1_eq.symm
              rw [hry, Function.update_self]
              dsimp only
              rw [hr1_eq, Function.update_self]
              dsimp only; omega
            · have hry : r ≠ ((rotTail (d + 1) hd2).symm.trans π) ⟨1, by omega⟩ :=
                fun h => hrr (h.trans hr1_eq)
              rw [Function.update_of_ne hry, Function.update_of_ne hrr]
          · ext x; simp
        have hne : ((σ, Function.update a rl ⟨(a rl).val - 1, by omega⟩,
            (rotTail (d + 1) hd2).symm.trans π),
            (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))) ≠ ((σ, a, π), j) := by
          intro h
          have := congrArg (fun q => q.2.val) h
          simp at this; exact hj0 this.symm
        refine ⟨hH2, hnb2, hinv, hne, fun t => ?_⟩
        funext r
        have hsucc1 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) t (Nat.zero_le t.val)
        have hsucc2 : j.succAbove t = t.castSucc := by
          rw [hj_last]
          exact Fin.succAbove_of_castSucc_lt _ _ t.isLt
        rw [hsucc1, hsucc2]
        unfold hemiVertex simplexVertex
        dsimp only
        by_cases hrr : r = rl
        · subst hrr
          have hsym1 : (((rotTail (d + 1) hd2).symm.trans π).symm rl).val = 1 := by
            change (rotTail (d + 1) hd2 (π.symm (π (Fin.last d)))).val = 1
            rw [Equiv.symm_apply_apply]
            unfold rotTail; simp only [Equiv.coe_fn_mk]
            split_ifs with h1 h2
            · exfalso; simp [Fin.last] at h1; omega
            · exfalso; simp [Fin.last] at h2
            · rfl
          have hsym2 : (π.symm rl).val = d := by
            change (π.symm (π (Fin.last d))).val = d; rw [Equiv.symm_apply_apply]; rfl
          simp only [Function.update_self, hsym1, hsym2]
          have hc1 : 1 < t.succ.succ.val := by change 1 < t.val + 2; omega
          have hc2 : ¬ (d < t.castSucc.succ.val) := by
            have := t.isLt; change ¬ (d < t.val + 1); omega
          simp only [hc1, hc2, ↓reduceIte]
          have : (((a rl).val - 1 : ℕ) : ℤ) + 1 = ((a rl).val : ℤ) := by omega
          rw [this]; ring
        · by_cases hr0 : r = π ⟨0, Nat.zero_lt_succ d⟩
          · subst hr0
            have hsym1 : (((rotTail (d + 1) hd2).symm.trans π).symm
                (π ⟨0, Nat.zero_lt_succ d⟩)).val = 0 := by
              change (rotTail (d + 1) hd2 (π.symm (π ⟨0, Nat.zero_lt_succ d⟩))).val = 0
              rw [Equiv.symm_apply_apply]; unfold rotTail; simp
            have hsym2 : (π.symm (π ⟨0, Nat.zero_lt_succ d⟩)).val = 0 := by
              rw [Equiv.symm_apply_apply]
            simp only [Function.update_of_ne hrr, hsym1, hsym2]
            have hc1 : 0 < t.succ.succ.val := Nat.succ_pos _
            have hc2 : 0 < t.castSucc.succ.val := Nat.succ_pos _
            simp only [hc1, hc2, ↓reduceIte]
          · have h1_lt : 1 ≤ (π.symm r).val ∧ (π.symm r).val + 1 < d + 1 := by
              have := (π.symm r).isLt
              have hne0 : (π.symm r).val ≠ 0 := fun h => hr0 (by
                have hsym_eq : π.symm r = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext h
                exact (π.apply_symm_apply r).symm.trans (congrArg π hsym_eq))
              have hne_d : (π.symm r).val ≠ d := fun h => hrr (by
                have hsym_eq : π.symm r = Fin.last d := Fin.ext h
                exact (π.apply_symm_apply r).symm.trans (congrArg π hsym_eq))
              omega
            have hsym1 : (((rotTail (d + 1) hd2).symm.trans π).symm r).val =
                (π.symm r).val + 1 := by
              change (rotTail (d + 1) hd2 (π.symm r)).val = (π.symm r).val + 1
              unfold rotTail; simp only [Equiv.coe_fn_mk]
              split_ifs <;> first | rfl | omega
            simp only [Function.update_of_ne hrr, hsym1]
            have hiff : ((π.symm r).val + 1 < t.val + 2) ↔ ((π.symm r).val < t.val + 1) := by omega
            by_cases hc : (π.symm r).val < t.val + 1
            · have hc1 : (π.symm r).val + 1 < t.succ.succ.val := hiff.mpr hc
              have hc2 : (π.symm r).val < t.castSucc.succ.val := hc
              simp only [hc1, hc2, ↓reduceIte]
            · have hc1 : ¬ ((π.symm r).val + 1 < t.succ.succ.val) := fun h => hc (hiff.mp h)
              have hc2 : ¬ ((π.symm r).val < t.castSucc.succ.val) := hc
              simp only [hc1, hc2, ↓reduceIte]
      · have ha0 : (a rl).val = 0 := by change ¬ (0 < (a rl).val) at hpos; omega
        have hrl_ne_last : rl ≠ Fin.last d := by
          intro heq
          apply hnb
          unfold isBdryHemi; dsimp only
          exact ⟨by rw [hj_last]; rfl, heq, heq ▸ ha0⟩
        have hfp : flipHemi hd ((σ, a, π), j) =
            ((Function.update σ rl (!σ rl), a, π), Fin.last d) := by
          unfold flipHemi; simp only [hj0, hjd, hpos, ↓reduceDIte]; rfl
        rw [hfp]
        have hH2 : isHemiSimplex (Nat.succ_pos d) (Function.update σ rl (!σ rl), a, π) := by
          unfold isHemiSimplex; dsimp only
          have hrl_ne_last' : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) ≠ rl := hrl_ne_last.symm
          rw [Function.update_of_ne hrl_ne_last']
          exact ⟨ha_r0, hσ_last⟩
        have hnb2 : ¬ isBdryHemi ((Function.update σ rl (!σ rl), a, π), Fin.last d) := by
          unfold isBdryHemi; dsimp only
          rintro ⟨_, heq, _⟩; exact hrl_ne_last heq
        have hinv : flipHemi hd ((Function.update σ rl (!σ rl), a, π), Fin.last d) =
            ((σ, a, π), j) := by
          have hne0 : (Fin.last d).val ≠ 0 := by simp [Fin.last]; omega
          have hnlt : ¬ ((Fin.last d).val < d) := by simp [Fin.last]
          have hstep : flipHemi hd ((Function.update σ rl (!σ rl), a, π), Fin.last d) =
              ((Function.update (Function.update σ rl (!σ rl)) rl
                (!Function.update σ rl (!σ rl) rl), a, π), Fin.last d) := by
            unfold flipHemi
            simp only [hne0, hnlt, hpos, ↓reduceDIte]; rfl
          rw [hstep]
          refine Prod.ext (Prod.ext ?_ rfl) hj_last.symm
          funext r
          by_cases hrr : r = rl
          · subst hrr; simp
          · simp [hrr]
        have hne : ((Function.update σ rl (!σ rl), a, π), Fin.last d) ≠
            ((σ, a, π), j) := by
          intro h
          have hσ := congrArg (fun q => q.1.1 rl) h
          dsimp only at hσ; rw [Function.update_self] at hσ
          cases σ rl <;> simp at hσ
        refine ⟨hH2, hnb2, hinv, hne, fun t => ?_⟩
        funext r
        have hsucc1 : (Fin.last d).succAbove t = t.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ t.isLt
        have hsucc2 : j.succAbove t = t.castSucc := by rw [hj_last]; exact hsucc1
        rw [hsucc1, hsucc2]
        unfold hemiVertex simplexVertex
        dsimp only
        by_cases hrr : r = rl
        · subst hrr
          have hsym2 : (π.symm rl).val = d := by
            change (π.symm (π (Fin.last d))).val = d; rw [Equiv.symm_apply_apply]; rfl
          have hc : ¬ (d < t.castSucc.succ.val) := by
            have := t.isLt; change ¬ (d < t.val + 1); omega
          rw [Function.update_self, hsym2, ha0]
          simp only [hc, ↓reduceIte]
          simp
        · simp [Function.update_of_ne hrr]

/-! ## Section 4: Double-Counting Modulo 2 & Cubical Ky Fan / Tucker Theorems -/

def embedEquator {d : ℕ} (u : Fin d → ℤ) : Fin (d + 1) → ℤ :=
  fun r => if h : r.val < d then u ⟨r.val, h⟩ else 0

private def extendPerm {d : ℕ} (π' : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun r := if h : r.val < d then (π' ⟨r.val, h⟩).castSucc else Fin.last d
  invFun r := if h : r.val < d then (π'.symm ⟨r.val, h⟩).castSucc else Fin.last d
  left_inv r := by
    dsimp only
    by_cases h : r.val < d
    · simp only [h, ↓reduceDIte]
      have h2 : (π' ⟨r.val, h⟩).castSucc.val < d := (π' ⟨r.val, h⟩).isLt
      simp only [h2, ↓reduceDIte]
      have heq : (⟨(π' ⟨r.val, h⟩).castSucc.val, h2⟩ : Fin d) = π' ⟨r.val, h⟩ := Fin.ext rfl
      rw [heq, Equiv.symm_apply_apply]
      exact Fin.ext rfl
    · simp only [h, ↓reduceDIte]
      have hnot : ¬ ((Fin.last d).val < d) := by simp [Fin.last]
      simp only [hnot, ↓reduceDIte]
      exact Fin.ext (by have := r.isLt; simp [Fin.last]; omega)
  right_inv r := by
    dsimp only
    by_cases h : r.val < d
    · simp only [h, ↓reduceDIte]
      have h2 : (π'.symm ⟨r.val, h⟩).castSucc.val < d := (π'.symm ⟨r.val, h⟩).isLt
      simp only [h2, ↓reduceDIte]
      have heq : (⟨(π'.symm ⟨r.val, h⟩).castSucc.val, h2⟩ : Fin d) = π'.symm ⟨r.val, h⟩ := Fin.ext rfl
      rw [heq, Equiv.apply_symm_apply]
      exact Fin.ext rfl
    · simp only [h, ↓reduceDIte]
      have hnot : ¬ ((Fin.last d).val < d) := by simp [Fin.last]
      simp only [hnot, ↓reduceDIte]
      exact Fin.ext (by have := r.isLt; simp [Fin.last]; omega)

private theorem hemiVertex_on_cube_bdry {d N : ℕ} (hd : 1 ≤ d)
    (s : CubicalSimplex d N) (hb : (s.2.1 (s.2.2 ⟨0, hd⟩)).val + 1 = N) (i : Fin d) :
    ∃ r : Fin d, (hemiVertex s i r).natAbs = N := by
  refine ⟨s.2.2 ⟨0, hd⟩, ?_⟩
  unfold hemiVertex simplexVertex signInt
  have hsym : (s.2.2.symm (s.2.2 ⟨0, hd⟩)).val = 0 := by rw [Equiv.symm_apply_apply]
  have hlt : 0 < i.succ.val := Nat.succ_pos _
  rw [hsym]
  simp only [hlt, ↓reduceIte]
  cases s.1 (s.2.2 ⟨0, hd⟩) <;> simp <;> omega

private theorem bd_alt_mod_two {d N : ℕ} (hd : 1 ≤ d)
    (lab : (Fin d → ℤ) → ℤ)
    (hno0 : ∀ u, (∀ r, (u r).natAbs ≤ N) → lab u ≠ 0)
    (hnocomp : ∀ u v, (∀ r, (u r).natAbs ≤ N) → (∀ r, (v r).natAbs ≤ N) →
      (∀ r, (u r - v r).natAbs ≤ 1) → lab u + lab v ≠ 0) :
    (Finset.univ.filter fun s : CubicalSimplex d N =>
      IsAltFn (fun k : Fin (d + 1) => lab (simplexVertex s k))).card % 2 =
    (Finset.univ.filter fun s : CubicalSimplex d N =>
      (s.2.1 (s.2.2 ⟨0, hd⟩)).val + 1 = N ∧
      IsPosAltFn (fun i : Fin d => lab (hemiVertex s i))).card % 2 := by
  let Ev : Finset (CubicalSimplex d N × Fin (d + 1)) :=
    Finset.univ.filter fun p =>
      IsPosAltFn ((fun k : Fin (d + 1) => lab (simplexVertex p.1 k)) ∘ p.2.succAbove)
  have hmod1 : Ev.card % 2 = (Ev.filter (isBdryBd hd)).card % 2 := by
    refine card_mod_two_of_involution Ev (isBdryBd hd) (flipBd hd) ?_ ?_ ?_
    · intro p hp hnb
      obtain ⟨hnb2, _, _, hverts⟩ := flipBd_props hd p hnb
      have hpos : IsPosAltFn ((fun k => lab (simplexVertex p.1 k)) ∘ p.2.succAbove) :=
        (Finset.mem_filter.mp hp).2
      have heq_fn : ((fun k => lab (simplexVertex (flipBd hd p).1 k)) ∘
          (flipBd hd p).2.succAbove) =
          ((fun k => lab (simplexVertex p.1 k)) ∘ p.2.succAbove) := by
        funext t; change lab (simplexVertex _ _) = lab (simplexVertex _ _); rw [hverts t]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnb2⟩
      rwa [heq_fn]
    · intro p _ hnb; exact (flipBd_props hd p hnb).2.1
    · intro p _ hnb; exact (flipBd_props hd p hnb).2.2.1
  have hbdry_card : (Ev.filter (isBdryBd hd)).card =
      (Finset.univ.filter fun s : CubicalSimplex d N =>
        (s.2.1 (s.2.2 ⟨0, hd⟩)).val + 1 = N ∧
        IsPosAltFn (fun i : Fin d => lab (hemiVertex s i))).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      have h1 := Finset.mem_filter.mp hp
      have hpos := (Finset.mem_filter.mp h1.1).2
      have hk_eq : p.2 = ⟨0, by omega⟩ := Fin.ext h1.2.1
      have heq_fn : ((fun k => lab (simplexVertex p.1 k)) ∘ p.2.succAbove) =
          (fun i : Fin d => lab (hemiVertex p.1 i)) := by
        funext i
        change lab (simplexVertex p.1 (p.2.succAbove i)) = lab (hemiVertex p.1 i)
        rw [hk_eq, Fin.succAbove_of_le_castSucc (⟨0, by omega⟩ : Fin (d + 1)) i (Nat.zero_le i.val)]
        rfl
      rw [heq_fn] at hpos
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2.2, hpos⟩
    · intro p₁ hp₁ p₂ hp₂ hs
      have hk₁ : p₁.2 = ⟨0, by omega⟩ := Fin.ext (Finset.mem_filter.mp hp₁).2.1
      have hk₂ : p₂.2 = ⟨0, by omega⟩ := Fin.ext (Finset.mem_filter.mp hp₂).2.1
      exact Prod.ext hs (hk₁.trans hk₂.symm)
    · intro s hs
      obtain ⟨_, haN, hpos⟩ := Finset.mem_filter.mp hs
      refine ⟨(s, ⟨0, by omega⟩), Finset.mem_filter.mpr ⟨?_, rfl, haN⟩, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq_fn : ((fun k : Fin (d + 1) => lab (simplexVertex s k)) ∘
          (⟨0, by omega⟩ : Fin (d + 1)).succAbove) =
          (fun i : Fin d => lab (hemiVertex s i)) := by
        funext i
        change lab (simplexVertex s ((⟨0, by omega⟩ : Fin (d + 1)).succAbove i)) =
          lab (hemiVertex s i)
        rw [Fin.succAbove_of_le_castSucc (⟨0, by omega⟩ : Fin (d + 1)) i (Nat.zero_le i.val)]
        rfl
      rwa [heq_fn]
  have hfiber_sum : Ev.card = ∑ s : CubicalSimplex d N,
      (Finset.univ.filter fun k : Fin (d + 1) =>
        IsPosAltFn ((fun k' => lab (simplexVertex s k')) ∘ k.succAbove)).card := by
    have heq_ev : Ev = Finset.univ.biUnion (fun s : CubicalSimplex d N =>
        (Finset.univ.filter fun k : Fin (d + 1) =>
          IsPosAltFn ((fun k' => lab (simplexVertex s k')) ∘ k.succAbove)).map
          ⟨fun k => (s, k), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext p
      dsimp only [Ev]
      rw [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro hp
        exact ⟨p.1, Finset.mem_univ _,
          Finset.mem_map.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, Prod.mk.eta⟩⟩
      · rintro ⟨s, _, hm⟩
        rcases Finset.mem_map.mp hm with ⟨k, hk, rfl⟩
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    rw [heq_ev, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun s _ => Finset.card_map _
    · intro s₁ _ s₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_map.mp hp₁
      obtain ⟨k₂, _, heq⟩ := Finset.mem_map.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
  have hsum_mod : (∑ s : CubicalSimplex d N,
      (Finset.univ.filter fun k : Fin (d + 1) =>
        IsPosAltFn ((fun k' => lab (simplexVertex s k')) ∘ k.succAbove)).card) % 2 =
      (∑ s : CubicalSimplex d N,
        if IsAltFn (fun k : Fin (d + 1) => lab (simplexVertex s k)) then 1 else 0) % 2 := by
    rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [posAlt_facet_parity
      (fun k => lab (simplexVertex s k))
      (fun k => hno0 _ (simplexVertex_in_cube s k))
      (fun k₁ k₂ => hnocomp _ _ (simplexVertex_in_cube s k₁) (simplexVertex_in_cube s k₂)
        (simplexVertex_adj s k₁ k₂))]
    split_ifs <;> rfl
  rw [← Finset.card_filter] at hsum_mod
  omega

private theorem bdry_posAlt_eq_hemi_alt {d N : ℕ} (hd : 1 ≤ d)
    (lab : (Fin d → ℤ) → ℤ)
    (hno0 : ∀ u, (∀ r, (u r).natAbs ≤ N) → lab u ≠ 0)
    (hantip : ∀ u, (∀ r, (u r).natAbs ≤ N) → (∃ r, (u r).natAbs = N) →
      lab (fun r => -u r) = -lab u) :
    (Finset.univ.filter fun s : CubicalSimplex d N =>
      (s.2.1 (s.2.2 ⟨0, hd⟩)).val + 1 = N ∧
      IsPosAltFn (fun i : Fin d => lab (hemiVertex s i))).card =
    (Finset.univ.filter fun s : CubicalSimplex d N =>
      isHemiSimplex hd s ∧
      IsAltFn (fun i : Fin d => lab (hemiVertex s i))).card := by
  let BdryPos := Finset.univ.filter fun s : CubicalSimplex d N =>
    (s.2.1 (s.2.2 ⟨0, hd⟩)).val + 1 = N ∧
    IsPosAltFn (fun i : Fin d => lab (hemiVertex s i))
  let Bp := BdryPos.filter fun s => s.1 ⟨d - 1, by omega⟩ = true
  let Bm := BdryPos.filter fun s => s.1 ⟨d - 1, by omega⟩ ≠ true
  have hsplit : Bp.card + Bm.card = BdryPos.card :=
    Finset.card_filter_add_card_filter_not (fun s : CubicalSimplex d N => s.1 ⟨d - 1, by omega⟩ = true)
  let HNeg := Finset.univ.filter fun s : CubicalSimplex d N =>
    isHemiSimplex hd s ∧ IsNegAltFn (fun i : Fin d => lab (hemiVertex s i))
  let HPos := Finset.univ.filter fun s : CubicalSimplex d N =>
    isHemiSimplex hd s ∧ IsPosAltFn (fun i : Fin d => lab (hemiVertex s i))
  have hBp_eq : Bp = HPos := by
    ext s
    dsimp only [Bp, BdryPos, HPos]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    unfold isHemiSimplex
    tauto
  have hBm_card : Bm.card = HNeg.card := by
    let negS : CubicalSimplex d N → CubicalSimplex d N :=
      fun s => (fun r => !s.1 r, s.2.1, s.2.2)
    have hneg_vert : ∀ (s : CubicalSimplex d N) (i : Fin d),
        hemiVertex (negS s) i = fun r => -hemiVertex s i r := by
      intro s i; funext r; unfold hemiVertex simplexVertex negS; simp [signInt_not]
    refine Finset.card_bij (fun s _ => negS s) ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsB, hnot_t⟩ := Finset.mem_filter.mp hs
      obtain ⟨_, haN, hpos⟩ := Finset.mem_filter.mp hsB
      have hsf : s.1 ⟨d - 1, by omega⟩ = false := by cases h : s.1 ⟨d - 1, by omega⟩ <;> simp_all
      have hH_negS : isHemiSimplex hd (negS s) := ⟨haN, by simp [negS, hsf]⟩
      have hfn_eq : (fun i : Fin d => lab (hemiVertex s i)) =
          (fun i : Fin d => -lab (hemiVertex (negS s) i)) := by
        funext i
        rw [hneg_vert s i, hantip (hemiVertex s i) (simplexVertex_in_cube s i.succ)
          (hemiVertex_on_cube_bdry hd s haN i), neg_neg]
      rw [hfn_eq] at hpos
      have hneg := (isPosAltFn_neg_iff (fun i => hno0 _ (simplexVertex_in_cube (negS s) i.succ))).mp hpos
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_negS, hneg⟩
    · intro s₁ _ s₂ _ heq
      rcases s₁ with ⟨σ₁, a₁, π₁⟩; rcases s₂ with ⟨σ₂, a₂, π₂⟩
      have h1 := Prod.mk.inj heq
      have h2 := Prod.mk.inj h1.2
      refine Prod.ext ?_ (Prod.ext h2.1 h2.2)
      funext r
      have hr := congrFun h1.1 r
      dsimp only [negS] at hr
      cases σ₁ r <;> cases σ₂ r <;> simp_all
    · intro s hs
      obtain ⟨_, ⟨haN, hst⟩, hneg⟩ := Finset.mem_filter.mp hs
      have hinv_s : negS (negS s) = s := by
        rcases s with ⟨σ, a, π⟩
        refine Prod.ext (funext fun r => Bool.not_not (σ r)) rfl
      refine ⟨negS s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haN, ?_⟩, ?_⟩,
        hinv_s⟩
      · have hfn_eq : (fun i : Fin d => lab (hemiVertex (negS s) i)) =
            (fun i : Fin d => -lab (hemiVertex s i)) := by
          funext i
          rw [hneg_vert s i, hantip (hemiVertex s i) (simplexVertex_in_cube s i.succ)
            (hemiVertex_on_cube_bdry hd s haN i)]
        rw [hfn_eq]
        exact (isPosAltFn_neg_iff (fun i => hno0 _ (simplexVertex_in_cube s i.succ))).mpr hneg
      · simp [negS, hst]
  have hdisj : Disjoint HPos HNeg := by
    refine Finset.disjoint_left.mpr fun s hsP hsN => ?_
    have hP := (Finset.mem_filter.mp hsP).2.2
    have hN := (Finset.mem_filter.mp hsN).2.2
    let g : Fin d → ℤ := fun i => lab (hemiVertex s i)
    let e := rkEquiv g hP.1
    let i₀ := e.symm ⟨0, hd⟩
    have hrk0 : tupleRank g i₀ = 0 := by
      have hmono := rkEquiv_strictMono g hP.1
      have h0 := tupleRank_of_strictMono hmono ⟨0, hd⟩
      have hcomp : tupleRank (g ∘ e.symm) ⟨0, hd⟩ = tupleRank g i₀ := by
        unfold tupleRank
        refine Finset.card_bij (fun j _ => e.symm j)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => e.symm.injective h) ?_
        intro k hk
        exact ⟨e k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [Function.comp] using (Finset.mem_filter.mp hk).2⟩, e.symm_apply_apply k⟩
      exact hcomp.symm.trans h0
    have hp0 : 0 < g i₀ := (hP.2 i₀).mpr (by rw [hrk0])
    have hn0 : g i₀ < 0 := (hN.2 i₀).mpr (by rw [hrk0])
    omega
  have hunion : HPos ∪ HNeg = Finset.univ.filter (fun s : CubicalSimplex d N =>
      isHemiSimplex hd s ∧ IsAltFn (fun i : Fin d => lab (hemiVertex s i))) := by
    ext s
    dsimp only [HPos, HNeg]
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    unfold IsAltFn
    tauto
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hBp_eq, ← hBm_card, hsplit]

private theorem hemi_alt_mod_two {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (lab : (Fin (d + 1) → ℤ) → ℤ)
    (hno0 : ∀ u, (∀ r, (u r).natAbs ≤ N) → lab u ≠ 0)
    (hnocomp : ∀ u v, (∀ r, (u r).natAbs ≤ N) → (∀ r, (v r).natAbs ≤ N) →
      (∀ r, (u r - v r).natAbs ≤ 1) → lab u + lab v ≠ 0) :
    (Finset.univ.filter fun s : CubicalSimplex (d + 1) N =>
      isHemiSimplex (Nat.succ_pos d) s ∧
      IsAltFn (fun i : Fin (d + 1) => lab (hemiVertex s i))).card % 2 =
    (Finset.univ.filter fun s' : CubicalSimplex d N =>
      (s'.2.1 (s'.2.2 ⟨0, hd⟩)).val + 1 = N ∧
      IsPosAltFn (fun i : Fin d => lab (embedEquator (hemiVertex s' i)))).card % 2 := by
  let HSet := Finset.univ.filter fun s : CubicalSimplex (d + 1) N => isHemiSimplex (Nat.succ_pos d) s
  let Ev : Finset (CubicalSimplex (d + 1) N × Fin (d + 1)) :=
    Finset.univ.filter fun p =>
      isHemiSimplex (Nat.succ_pos d) p.1 ∧
      IsPosAltFn ((fun i : Fin (d + 1) => lab (hemiVertex p.1 i)) ∘ p.2.succAbove)
  have hmod1 : Ev.card % 2 = (Ev.filter isBdryHemi).card % 2 := by
    refine card_mod_two_of_involution Ev isBdryHemi (flipHemi hd) ?_ ?_ ?_
    · intro p hp hnb
      obtain ⟨_, hH, hpos⟩ := Finset.mem_filter.mp hp
      obtain ⟨hH2, hnb2, _, _, hverts⟩ := flipHemi_props hd p hH hnb
      have heq_fn : ((fun i : Fin (d + 1) => lab (hemiVertex (flipHemi hd p).1 i)) ∘
          (flipHemi hd p).2.succAbove) =
          ((fun i : Fin (d + 1) => lab (hemiVertex p.1 i)) ∘ p.2.succAbove) := by
        funext t
        change lab (hemiVertex _ _) = lab (hemiVertex _ _)
        rw [hverts t]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH2, ?_⟩, hnb2⟩
      rwa [heq_fn]
    · intro p hp hnb; exact (flipHemi_props hd p (Finset.mem_filter.mp hp).2.1 hnb).2.2.1
    · intro p hp hnb; exact (flipHemi_props hd p (Finset.mem_filter.mp hp).2.1 hnb).2.2.2.1
  have hfiber_sum : Ev.card = ∑ s ∈ HSet,
      (Finset.univ.filter fun j : Fin (d + 1) =>
        IsPosAltFn ((fun i => lab (hemiVertex s i)) ∘ j.succAbove)).card := by
    have heq_ev : Ev = HSet.biUnion (fun s =>
        (Finset.univ.filter fun j : Fin (d + 1) =>
          IsPosAltFn ((fun i => lab (hemiVertex s i)) ∘ j.succAbove)).map
          ⟨fun j => (s, j), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext p
      dsimp only [Ev, HSet]
      rw [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro hp
        exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩,
          Finset.mem_map.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩, Prod.mk.eta⟩⟩
      · rintro ⟨s, hs, hm⟩
        rcases Finset.mem_map.mp hm with ⟨j, hj, rfl⟩
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp hj).2⟩
    rw [heq_ev, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun s _ => Finset.card_map _
    · intro s₁ _ s₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hp₁
      obtain ⟨j₂, _, heq⟩ := Finset.mem_map.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
  have hsum_mod : (∑ s ∈ HSet,
      (Finset.univ.filter fun j : Fin (d + 1) =>
        IsPosAltFn ((fun i => lab (hemiVertex s i)) ∘ j.succAbove)).card) % 2 =
      (∑ s ∈ HSet,
        if IsAltFn (fun i : Fin (d + 1) => lab (hemiVertex s i)) then 1 else 0) % 2 := by
    rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [posAlt_facet_parity
      (fun i => lab (hemiVertex s i))
      (fun i => hno0 _ (simplexVertex_in_cube s i.succ))
      (fun i₁ i₂ => hnocomp _ _ (simplexVertex_in_cube s i₁.succ) (simplexVertex_in_cube s i₂.succ)
        (simplexVertex_adj s i₁.succ i₂.succ))]
    split_ifs <;> rfl
  rw [← Finset.card_filter] at hsum_mod
  have hH_filter_eq : (HSet.filter fun s =>
      IsAltFn (fun i : Fin (d + 1) => lab (hemiVertex s i))) =
      (Finset.univ.filter fun s : CubicalSimplex (d + 1) N =>
        isHemiSimplex (Nat.succ_pos d) s ∧
        IsAltFn (fun i : Fin (d + 1) => lab (hemiVertex s i))) := by
    ext s; dsimp only [HSet]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hH_filter_eq] at hsum_mod
  -- Explicit equator bijection `liftEq : CubicalSimplex d N → CubicalSimplex (d + 1) N × Fin (d + 1)`
  let liftEq (s' : CubicalSimplex d N) : CubicalSimplex (d + 1) N :=
    (fun r => if h : r.val < d then s'.1 ⟨r.val, h⟩ else true,
     fun r => if h : r.val < d then s'.2.1 ⟨r.val, h⟩ else ⟨0, hN⟩,
     extendPerm s'.2.2)
  have hlift_vert : ∀ (s' : CubicalSimplex d N) (t : Fin d),
      hemiVertex (liftEq s') ((Fin.last d).succAbove t) = embedEquator (hemiVertex s' t) := by
    intro s' t
    rw [Fin.succAbove_of_castSucc_lt _ _ t.isLt]
    funext r
    unfold hemiVertex simplexVertex liftEq embedEquator
    dsimp only
    by_cases hr : r.val < d
    · simp only [hr, ↓reduceDIte]
      have hsym : ((extendPerm s'.2.2).symm r).val = (s'.2.2.symm ⟨r.val, hr⟩).val := by
        change (if h : r.val < d then (s'.2.2.symm ⟨r.val, h⟩).castSucc else Fin.last d).val = _
        simp [hr]
      rw [hsym]
      rfl
    · simp only [hr, ↓reduceDIte, signInt]
      have hr_eq : r = Fin.last d := Fin.ext (by have := r.isLt; simp [Fin.last]; omega)
      have hsym : ((extendPerm s'.2.2).symm r).val = d := by
        subst hr_eq
        unfold extendPerm; simp [Fin.last]
      rw [hsym]
      have hnlt : ¬ (d < t.castSucc.succ.val) := by
        have := t.isLt; change ¬ (d < t.val + 1); omega
      simp only [hnlt, ↓reduceIte]
      ring
  have heq_bdry : (Ev.filter isBdryHemi).card =
      (Finset.univ.filter fun s' : CubicalSimplex d N =>
        (s'.2.1 (s'.2.2 ⟨0, hd⟩)).val + 1 = N ∧
        IsPosAltFn (fun i : Fin d => lab (embedEquator (hemiVertex s' i)))).card := by
    symm
    refine Finset.card_bij (fun s' _ => (liftEq s', Fin.last d)) ?_ ?_ ?_
    · intro s' hs'
      obtain ⟨_, haN, hpos⟩ := Finset.mem_filter.mp hs'
      have hH_lift : isHemiSimplex (Nat.succ_pos d) (liftEq s') := by
        unfold isHemiSimplex; dsimp only [liftEq]
        constructor
        · have h0 : (extendPerm s'.2.2 ⟨0, Nat.succ_pos d⟩).val < d := by
            unfold extendPerm; simp [show 0 < d from hd, (s'.2.2 ⟨0, hd⟩).isLt]
          simp only [h0, ↓reduceDIte]
          have heq : (⟨(extendPerm s'.2.2 ⟨0, Nat.succ_pos d⟩).val, h0⟩ : Fin d) =
              s'.2.2 ⟨0, hd⟩ := by
            ext; unfold extendPerm; simp [show 0 < d from hd]
          rwa [heq]
        · have hn : ¬ ((⟨d + 1 - 1, by omega⟩ : Fin (d + 1)).val < d) := by dsimp; omega
          simp only [hn, ↓reduceDIte]
      have hbd_lift : isBdryHemi (liftEq s', Fin.last d) := by
        unfold isBdryHemi liftEq extendPerm
        simp only [Equiv.coe_fn_mk]
        refine ⟨rfl, ?_, ?_⟩
        · split_ifs with h
          · exfalso; simp [Fin.last] at h
          · rfl
        · split_ifs with h
          · exfalso; simp [Fin.last] at h
          · rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_lift, ?_⟩, hbd_lift⟩
      have hfn : ((fun i : Fin (d + 1) => lab (hemiVertex (liftEq s') i)) ∘ (Fin.last d).succAbove) =
          (fun i : Fin d => lab (embedEquator (hemiVertex s' i))) := by
        funext t
        change lab (hemiVertex (liftEq s') ((Fin.last d).succAbove t)) = _
        rw [hlift_vert s' t]
      rwa [hfn]
    · intro s₁ _ s₂ _ heq
      have hs := (Prod.mk.inj heq).1
      rcases s₁ with ⟨σ₁, a₁, π₁⟩; rcases s₂ with ⟨σ₂, a₂, π₂⟩
      have h1 := Prod.mk.inj hs
      have h2 := Prod.mk.inj h1.2
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext r
        have hr := congrFun h1.1 r.castSucc
        dsimp only [liftEq] at hr
        simp only [Fin.val_castSucc, r.isLt, ↓reduceDIte] at hr
        exact hr
      · funext r
        have hr := congrFun h2.1 r.castSucc
        dsimp only [liftEq] at hr
        simp only [Fin.val_castSucc, r.isLt, ↓reduceDIte] at hr
        exact hr
      · ext r
        have hr := congrArg (fun f : Equiv.Perm (Fin (d + 1)) => (f r.castSucc).val) h2.2
        dsimp only [liftEq, extendPerm] at hr
        simp only [Equiv.coe_fn_mk, Fin.val_castSucc, r.isLt, ↓reduceDIte] at hr
        exact hr
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpEv, hj_d, hπ_last, ha_last⟩
      obtain ⟨_, ⟨haN, hσ_last⟩, hpos⟩ := Finset.mem_filter.mp hpEv
      rcases p with ⟨⟨σ, a, π⟩, j⟩
      dsimp only at hj_d hπ_last ha_last haN hσ_last hpos
      have hj_eq : j = Fin.last d := Fin.ext hj_d
      have hπ_lt : ∀ r : Fin d, (π r.castSucc).val < d := by
        intro r
        have := (π r.castSucc).isLt
        have hne : (π r.castSucc).val ≠ d := by
          intro heq
          have harg : π r.castSucc = π (Fin.last d) := by
            rw [hπ_last]; exact Fin.ext heq
          have := π.injective harg
          exact absurd (congrArg Fin.val this) (Nat.ne_of_lt r.isLt)
        omega
      have hπs_lt : ∀ r : Fin d, (π.symm r.castSucc).val < d := by
        intro r
        have := (π.symm r.castSucc).isLt
        have hne : (π.symm r.castSucc).val ≠ d := by
          intro heq
          have harg : π (π.symm r.castSucc) = π (Fin.last d) :=
            congrArg π (Fin.ext heq)
          rw [Equiv.apply_symm_apply, hπ_last] at harg
          exact absurd (congrArg Fin.val harg) (Nat.ne_of_lt r.isLt)
        omega
      let π' : Equiv.Perm (Fin d) :=
        { toFun := fun r => ⟨(π r.castSucc).val, hπ_lt r⟩
          invFun := fun r => ⟨(π.symm r.castSucc).val, hπs_lt r⟩
          left_inv := fun r => Fin.ext (by
            dsimp only
            have hcast : (⟨(π r.castSucc).val, hπ_lt r⟩ : Fin d).castSucc = π r.castSucc := Fin.ext rfl
            rw [hcast, Equiv.symm_apply_apply]; rfl)
          right_inv := fun r => Fin.ext (by
            dsimp only
            have hcast : (⟨(π.symm r.castSucc).val, hπs_lt r⟩ : Fin d).castSucc = π.symm r.castSucc := Fin.ext rfl
            rw [hcast, Equiv.apply_symm_apply]; rfl) }
      let s' : CubicalSimplex d N := (fun r => σ r.castSucc, fun r => a r.castSucc, π')
      have hlift_eq : liftEq s' = (σ, a, π) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext r
          dsimp only [liftEq, s']
          by_cases hr : r.val < d
          · simp [hr]
          · simp only [hr, ↓reduceDIte]
            have hr_last : r = Fin.last d := Fin.ext (by have := r.isLt; simp [Fin.last]; omega)
            rw [hr_last]; exact hσ_last.symm
        · funext r
          dsimp only [liftEq, s']
          by_cases hr : r.val < d
          · simp [hr]
          · simp only [hr, ↓reduceDIte]
            have hr_last : r = Fin.last d := Fin.ext (by have := r.isLt; simp [Fin.last]; omega)
            rw [hr_last]
            exact Fin.ext ha_last.symm
        · ext r
          dsimp only [liftEq, extendPerm, s', π']
          by_cases hr : r.val < d
          · simp [hr]
          · simp only [Equiv.coe_fn_mk, hr, ↓reduceDIte]
            have hr_last : r = Fin.last d := Fin.ext (by have := r.isLt; simp [Fin.last]; omega)
            rw [hr_last, hπ_last]
      refine ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        Prod.ext hlift_eq hj_eq.symm⟩
      · have hπ0 : (s'.2.2 ⟨0, hd⟩).castSucc = π ⟨0, Nat.succ_pos d⟩ := Fin.ext rfl
        change (a (s'.2.2 ⟨0, hd⟩).castSucc).val + 1 = N
        rwa [hπ0]
      · rw [hj_eq, ← hlift_eq] at hpos
        have hfn : ((fun i : Fin (d + 1) => lab (hemiVertex (liftEq s') i)) ∘ (Fin.last d).succAbove) =
            (fun i : Fin d => lab (embedEquator (hemiVertex s' i))) := by
          funext t
          change lab (hemiVertex (liftEq s') ((Fin.last d).succAbove t)) = _
          rw [hlift_vert s' t]
        rwa [← hfn]
  omega

/-- Base case `d = 1`: on `[-N, N]^1`, there is **unique** boundary `IsPosAltFn` 0-simplex (`1 % 2 = 1`). -/
private theorem bdry_posAlt_one_odd {N : ℕ} (hN : 1 ≤ N)
    (lab : (Fin 1 → ℤ) → ℤ)
    (hno0 : ∀ u, (∀ r, (u r).natAbs ≤ N) → lab u ≠ 0)
    (hantip : ∀ u, (∀ r, (u r).natAbs ≤ N) → (∃ r, (u r).natAbs = N) →
      lab (fun r => -u r) = -lab u) :
    (Finset.univ.filter fun s : CubicalSimplex 1 N =>
      (s.2.1 (s.2.2 ⟨0, Nat.one_pos⟩)).val + 1 = N ∧
      IsPosAltFn (fun i : Fin 1 => lab (hemiVertex s i))).card % 2 = 1 := by
  let a₀ : Fin 1 → Fin N := fun _ => ⟨N - 1, by omega⟩
  let π₀ : Equiv.Perm (Fin 1) := Equiv.refl (Fin 1)
  let s_pos : CubicalSimplex 1 N := (fun _ => true, a₀, π₀)
  let s_neg : CubicalSimplex 1 N := (fun _ => false, a₀, π₀)
  have hchar : ∀ s : CubicalSimplex 1 N,
      (s.2.1 (s.2.2 ⟨0, Nat.one_pos⟩)).val + 1 = N ↔ (s = s_pos ∨ s = s_neg) := by
    intro s
    constructor
    · intro haN
      rcases s with ⟨σ, a, π⟩
      dsimp only at haN
      have hπ_eq : π = π₀ := Equiv.ext fun _ => Subsingleton.elim _ _
      have ha_eq : a = a₀ := by
        funext x
        have hx : x = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
        subst hx
        rw [hπ_eq] at haN
        exact Fin.ext (by simp [a₀, π₀] at haN ⊢; omega)
      by_cases hσ : σ ⟨0, Nat.one_pos⟩ = true
      · left
        refine Prod.ext ?_ (Prod.ext ha_eq hπ_eq)
        funext x; rw [Subsingleton.elim x ⟨0, Nat.one_pos⟩]; exact hσ
      · right
        refine Prod.ext ?_ (Prod.ext ha_eq hπ_eq)
        funext x; rw [Subsingleton.elim x ⟨0, Nat.one_pos⟩]
        cases h : σ ⟨0, Nat.one_pos⟩ <;> simp_all [s_neg]
    · rintro (rfl | rfl) <;> simp [s_pos, s_neg, a₀] <;> omega
  have hposAlt_one : ∀ g : Fin 1 → ℤ, IsPosAltFn g ↔ 0 < g ⟨0, Nat.one_pos⟩ := by
    intro g
    unfold IsPosAltFn tupleRank
    have hrk0 : (Finset.univ.filter fun j : Fin 1 => (g j).natAbs < (g ⟨0, Nat.one_pos⟩).natAbs) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_
      rw [Subsingleton.elim j ⟨0, Nat.one_pos⟩] at hj
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp hj).2
    constructor
    · intro h
      have h0 := h.2 ⟨0, Nat.one_pos⟩
      rw [hrk0] at h0
      exact h0.mpr rfl
    · intro hg0
      refine ⟨fun i j _ => Subsingleton.elim i j, fun i => ?_⟩
      rw [Subsingleton.elim i ⟨0, Nat.one_pos⟩, hrk0]
      exact ⟨fun _ => rfl, fun _ => hg0⟩
  have hv_neg : hemiVertex s_neg ⟨0, Nat.one_pos⟩ = fun r => -hemiVertex s_pos ⟨0, Nat.one_pos⟩ r := by
    funext r
    dsimp [hemiVertex, simplexVertex, s_pos, s_neg, signInt]
    ring
  have hlab_neg : lab (hemiVertex s_neg ⟨0, Nat.one_pos⟩) = -lab (hemiVertex s_pos ⟨0, Nat.one_pos⟩) := by
    rw [hv_neg]
    exact hantip (hemiVertex s_pos ⟨0, Nat.one_pos⟩) (simplexVertex_in_cube s_pos 1)
      (hemiVertex_on_cube_bdry Nat.one_pos s_pos (by simp [s_pos, a₀]; omega) ⟨0, Nat.one_pos⟩)
  have hlab_nz : lab (hemiVertex s_pos ⟨0, Nat.one_pos⟩) ≠ 0 :=
    hno0 _ (simplexVertex_in_cube s_pos 1)
  let BSet := Finset.univ.filter fun s : CubicalSimplex 1 N =>
    (s.2.1 (s.2.2 ⟨0, Nat.one_pos⟩)).val + 1 = N ∧
    IsPosAltFn (fun i : Fin 1 => lab (hemiVertex s i))
  by_cases hgt : 0 < lab (hemiVertex s_pos ⟨0, Nat.one_pos⟩)
  · have hB_eq : BSet = {s_pos} := by
      ext s
      simp only [BSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hchar s, hposAlt_one]
      constructor
      · rintro ⟨rfl | rfl, hs⟩
        · rfl
        · rw [hlab_neg] at hs; omega
      · rintro rfl; exact ⟨Or.inl rfl, hgt⟩
    change BSet.card % 2 = 1
    simp [hB_eq]
  · have hlt_neg : 0 < lab (hemiVertex s_neg ⟨0, Nat.one_pos⟩) := by rw [hlab_neg]; omega
    have hB_eq : BSet = {s_neg} := by
      ext s
      simp only [BSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hchar s, hposAlt_one]
      constructor
      · rintro ⟨rfl | rfl, hs⟩
        · exact (hgt hs).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hlt_neg⟩
    change BSet.card % 2 = 1
    simp [hB_eq]

/-- Dimension induction `d ≥ 1`: boundary `IsPosAltFn` count is always odd! -/
private theorem bdry_posAlt_odd :
    ∀ (d : ℕ) (hd : 1 ≤ d) {N : ℕ}, 1 ≤ N →
      ∀ (lab : (Fin d → ℤ) → ℤ),
      (∀ u, (∀ r, (u r).natAbs ≤ N) → lab u ≠ 0) →
      (∀ u, (∀ r, (u r).natAbs ≤ N) → (∃ r, (u r).natAbs = N) →
        lab (fun r => -u r) = -lab u) →
      (∀ u v, (∀ r, (u r).natAbs ≤ N) → (∀ r, (v r).natAbs ≤ N) →
        (∀ r, (u r - v r).natAbs ≤ 1) → lab u + lab v ≠ 0) →
      (Finset.univ.filter fun s : CubicalSimplex d N =>
        (s.2.1 (s.2.2 ⟨0, hd⟩)).val + 1 = N ∧
        IsPosAltFn (fun i : Fin d => lab (hemiVertex s i))).card % 2 = 1 := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ m ih =>
    intro hd N hN lab hno0 hantip hnocomp
    by_cases hm0 : m = 0
    · subst hm0
      exact bdry_posAlt_one_odd hN lab hno0 hantip
    · have hm1 : 1 ≤ m := by omega
      rw [bdry_posAlt_eq_hemi_alt hd lab hno0 hantip,
        hemi_alt_mod_two hm1 hN lab hno0 hnocomp]
      let lab' : (Fin m → ℤ) → ℤ := fun u => lab (embedEquator u)
      have h_in : ∀ (u : Fin m → ℤ), (∀ r, (u r).natAbs ≤ N) →
          ∀ r : Fin (m + 1), (embedEquator u r).natAbs ≤ N := by
        intro u hu r
        unfold embedEquator
        by_cases hr : r.val < m
        · simp [hr, hu ⟨r.val, hr⟩]
        · simp [hr]
      refine ih hm1 hN lab'
        (fun u hu => hno0 _ (h_in u hu))
        (fun u hu ⟨r₀, hr₀⟩ => ?_)
        (fun u v hu hv hadj => hnocomp _ _ (h_in u hu) (h_in v hv) fun r => ?_)
      · have heq_neg : embedEquator (fun r => -u r) = fun r => -embedEquator u r := by
          funext r; unfold embedEquator; split_ifs <;> simp
        dsimp only [lab']
        rw [heq_neg]
        refine hantip (embedEquator u) (h_in u hu) ⟨r₀.castSucc, ?_⟩
        unfold embedEquator; simp [r₀.isLt, hr₀]
      · unfold embedEquator
        by_cases hr : r.val < m
        · simp [hr, hadj ⟨r.val, hr⟩]
        · simp [hr]

/-- **Combinatorial Cubical Ky Fan Theorem**: if `lab : (Fin d → ℤ) → ℤ` (`d ≥ 1, N ≥ 1`) is
nonzero on `[-N, N]^d`, antipodal on `∂ [-N, N]^d`, and has no `ℓ_∞`-adjacent complementary
pair (`‖u - v‖_∞ ≤ 1 ⟹ lab u + lab v ≠ 0`), then the number of alternating `d`-simplices
in `[-N, N]^d` is **odd** (in particular, at least one alternating `d`-simplex exists). -/
theorem cubical_ky_fan_parity {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (lab : (Fin d → ℤ) → ℤ)
    (hno0 : ∀ u, (∀ r, (u r).natAbs ≤ N) → lab u ≠ 0)
    (hantip : ∀ u, (∀ r, (u r).natAbs ≤ N) → (∃ r, (u r).natAbs = N) →
      lab (fun r => -u r) = -lab u)
    (hnocomp : ∀ u v, (∀ r, (u r).natAbs ≤ N) → (∀ r, (v r).natAbs ≤ N) →
      (∀ r, (u r - v r).natAbs ≤ 1) → lab u + lab v ≠ 0) :
    (Finset.univ.filter fun s : CubicalSimplex d N =>
      IsAltFn (fun k : Fin (d + 1) => lab (simplexVertex s k))).card % 2 = 1 := by
  rw [bd_alt_mod_two hd lab hno0 hnocomp]
  exact bdry_posAlt_odd d hd hN lab hno0 hantip hnocomp

/-- **Combinatorial Cubical Tucker's Lemma**: for any `d ≥ 1, N ≥ 1` and any map
`lab : (Fin d → ℤ) → ℤ` taking values in `{±1, ..., ±d}` on `[-N, N]^d` that is antipodal on
the boundary `∂ [-N, N]^d` (`∃ r, |u r| = N ⟹ lab (-u) = -lab u`), there exist two
`ℓ_∞`-adjacent grid points `u, v ∈ [-N, N]^d` (`∀ r, |u r - v r| ≤ 1`) with `lab u + lab v = 0`. -/
theorem cubical_tucker_lemma {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (lab : (Fin d → ℤ) → ℤ)
    (hbnd : ∀ u, (∀ r, (u r).natAbs ≤ N) → 1 ≤ (lab u).natAbs ∧ (lab u).natAbs ≤ d)
    (hantip : ∀ u, (∀ r, (u r).natAbs ≤ N) → (∃ r, (u r).natAbs = N) →
      lab (fun r => -u r) = -lab u) :
    ∃ u v : Fin d → ℤ,
      (∀ r, (u r).natAbs ≤ N) ∧ (∀ r, (v r).natAbs ≤ N) ∧
      (∀ r, (u r - v r).natAbs ≤ 1) ∧ lab u + lab v = 0 := by
  by_contra hnot
  push Not at hnot
  have hno0 : ∀ u, (∀ r, (u r).natAbs ≤ N) → lab u ≠ 0 := by
    intro u hu h0
    have := (hbnd u hu).1
    rw [h0] at this; simp at this
  have hodd := cubical_ky_fan_parity hd hN lab hno0 hantip hnot
  have hemp : (Finset.univ.filter fun s : CubicalSimplex d N =>
      IsAltFn (fun k : Fin (d + 1) => lab (simplexVertex s k))) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_
    exact not_isAltFn_of_bounded
      (fun k : Fin (d + 1) => lab (simplexVertex s k))
      (fun k => hbnd _ (simplexVertex_in_cube s k))
      (Finset.mem_filter.mp hs).2
  rw [hemp] at hodd
  simp at hodd

end K5.Schrijver
