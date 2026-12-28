import K5.Core.Basic

namespace K5.Shadow

def dropMin {m : ℕ} : ℕ → Finset (Fin m) → Finset (Fin m)
  | 0, s => s
  | k + 1, s => if h : s.Nonempty then dropMin k (s.erase (s.min' h)) else ∅

theorem shadow_iterate_initSeg {m : ℕ} :
    ∀ (k : ℕ) (s : Finset (Fin m)), k < s.card →
      (Finset.shadow^[k] (Finset.Colex.initSeg s)) = Finset.Colex.initSeg (dropMin k s)
  | 0, _, _ => rfl
  | k + 1, s, hk => by
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    rw [Function.iterate_succ_apply, Finset.Colex.shadow_initSeg hs]
    have hcard : (s.erase (s.min' hs)).card = s.card - 1 :=
      Finset.card_erase_of_mem (Finset.min'_mem s hs)
    simp only [dropMin, hs, ↓reduceDIte]
    exact shadow_iterate_initSeg k (s.erase (s.min' hs)) (by omega)

theorem iterated_kk_fin {m r : ℕ} {𝒜 𝒞 : Finset (Finset (Fin m))}
    (h₁ : (𝒜 : Set (Finset (Fin m))).Sized r) (h₂ : 𝒞.card ≤ 𝒜.card)
    (h₃ : Finset.Colex.IsInitSeg 𝒞 r) :
    ∀ k : ℕ, (Finset.shadow^[k] 𝒞).card ≤ (Finset.shadow^[k] 𝒜).card
  | 0 => h₂
  | k + 1 => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact iterated_kk_fin h₁.shadow (Finset.kruskal_katona h₁ h₂ h₃) h₃.shadow k

theorem shadow_card_ge_of_witness {m r k c v : ℕ}
    (s : Finset (Fin m)) (hr : s.card = r) (hk : k < r)
    (hc : (Finset.Colex.initSeg s).card ≤ c)
    (hv : v ≤ (Finset.Colex.initSeg (dropMin k s)).card)
    (𝒜 : Finset (Finset (Fin m)))
    (h𝒜 : (𝒜 : Set (Finset (Fin m))).Sized r) (hcard : c ≤ 𝒜.card) :
    v ≤ (Finset.shadow^[k] 𝒜).card := by
  have hinit : Finset.Colex.IsInitSeg (Finset.Colex.initSeg s) r :=
    hr ▸ Finset.Colex.isInitSeg_initSeg
  have hkk := iterated_kk_fin h𝒜 (hc.trans hcard) hinit k
  rw [shadow_iterate_initSeg k s (by omega)] at hkk
  exact hv.trans hkk

def evalJumps : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (c, v) :: rest, n => if c ≤ n then v else evalJumps rest n

end K5.Shadow


namespace K5.Shadow

/-- Exact closed-form cardinality of `Finset.Colex.initSeg s`:
`1 + ∑_{i=1}^r C(x_i, i)` where `x_1 < ... < x_r` are the elements of `s`.
Evaluates in `O(|s|^2)` arithmetic operations without enumerating `powersetCard`. -/
def colexCard {m : ℕ} (s : Finset (Fin m)) : ℕ :=
  1 + ∑ x ∈ s, x.val.choose ((s.filter (· ≤ x)).card)

private theorem le_max_of_mem_initSeg {m : ℕ} {s t : Finset (Fin m)}
    (hs : s.Nonempty) (ht : t ∈ Finset.Colex.initSeg s) :
    ∀ y ∈ t, y ≤ s.max' hs := by
  rw [Finset.Colex.mem_initSeg] at ht
  rcases ht with ⟨_, hle⟩
  intro y hy
  by_contra! hgt
  let B := t.filter (fun z => s.max' hs < z)
  have hBne : B.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hgt⟩⟩
  let z := B.max' hBne
  have hzB : z ∈ B := Finset.max'_mem B hBne
  obtain ⟨hzt, hzs_gt⟩ := Finset.mem_filter.mp hzB
  have hzs : z ∉ s := fun h => (lt_irrefl z) ((Finset.le_max' s z h).trans_lt hzs_gt)
  have hlt : toColex s < toColex t := by
    rw [Finset.Colex.lt_iff_exists_filter_lt]
    refine ⟨z, Finset.mem_sdiff.mpr ⟨hzt, hzs⟩, ?_⟩
    have hs_emp : s.filter (fun a => z < a) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha
      exact not_lt_of_ge ((Finset.le_max' s a ha).trans hzs_gt.le)
    have ht_emp : t.filter (fun a => z < a) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha hza
      exact not_lt_of_ge (Finset.le_max' B a (Finset.mem_filter.mpr ⟨ha, hzs_gt.trans hza⟩)) hza
    rw [hs_emp, ht_emp]
  exact not_lt_of_ge hle hlt

private theorem toColex_insert_max_le {m : ℕ} {s' t' : Finset (Fin m)} {x : Fin m}
    (hsx : ∀ a ∈ s', a < x) (htx : ∀ a ∈ t', a < x) :
    toColex (insert x t') ≤ toColex (insert x s') ↔
      toColex t' ≤ toColex s' := by
  rw [← not_lt, ← not_lt, Finset.Colex.lt_iff_exists_filter_lt, Finset.Colex.lt_iff_exists_filter_lt]
  apply not_congr
  constructor
  · rintro ⟨w, hw, hfilt⟩
    obtain ⟨hwt, hws⟩ := Finset.mem_sdiff.mp hw
    have hwx_ne : w ≠ x := fun e => hws (e ▸ Finset.mem_insert_self x s')
    have hwt' : w ∈ t' := Finset.mem_of_mem_insert_of_ne hwt hwx_ne
    have hws' : w ∉ s' := fun h => hws (Finset.mem_insert_of_mem h)
    refine ⟨w, Finset.mem_sdiff.mpr ⟨hwt', hws'⟩, ?_⟩
    ext a
    simp only [Finset.mem_filter]
    have h1 := congrArg (fun X => a ∈ X) hfilt
    simp only [Finset.mem_filter, Finset.mem_insert] at h1
    have hax : a ∈ s' ∨ a ∈ t' → a ≠ x := by
      rintro (h | h) rfl
      · exact lt_irrefl a (hsx a h)
      · exact lt_irrefl a (htx a h)
    constructor
    · rintro ⟨has, hwa⟩
      have hne : a ≠ x := hax (Or.inl has)
      have h' : (a = x ∨ a ∈ t') ∧ w < a := h1.mp ⟨Or.inr has, hwa⟩
      exact ⟨h'.1.resolve_left hne, hwa⟩
    · rintro ⟨hat, hwa⟩
      have hne : a ≠ x := hax (Or.inr hat)
      have h' : (a = x ∨ a ∈ s') ∧ w < a := h1.mpr ⟨Or.inr hat, hwa⟩
      exact ⟨h'.1.resolve_left hne, hwa⟩
  · rintro ⟨w, hw, hfilt⟩
    obtain ⟨hwt', hws'⟩ := Finset.mem_sdiff.mp hw
    have hwx_lt : w < x := htx w hwt'
    refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hwt', ?_⟩, ?_⟩
    · simp [hwx_lt.ne, hws']
    · ext a
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hax : a = x
      · subst hax; simp [hwx_lt]
      · simp only [hax, false_or]
        have h1 := congrArg (fun X => a ∈ X) hfilt
        simp only [Finset.mem_filter] at h1
        rw [h1]

theorem initSeg_card_eq_colexCard {m : ℕ} (s : Finset (Fin m)) :
    (Finset.Colex.initSeg s).card = colexCard s := by
  induction hn : s.card generalizing s with
  | zero =>
    have hs_emp : s = ∅ := Finset.card_eq_zero.mp hn
    subst hs_emp
    have hinit : Finset.Colex.initSeg (∅ : Finset (Fin m)) = {∅} := by
      ext t
      rw [Finset.Colex.mem_initSeg, Finset.mem_singleton]
      constructor
      · rintro ⟨hc, _⟩; exact Finset.card_eq_zero.mp hc.symm
      · rintro rfl; exact ⟨rfl, le_rfl⟩
    rw [hinit]
    simp [colexCard]
  | succ k ih =>
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    let x := s.max' hs
    have hxs : x ∈ s := Finset.max'_mem s hs
    let s' := s.erase x
    have hs'_card : s'.card = k := by
      rw [Finset.card_erase_of_mem hxs, hn]; rfl
    have hs'_lt : ∀ a ∈ s', a < x := fun a ha =>
      lt_of_le_of_ne (Finset.le_max' s a (Finset.mem_of_mem_erase ha)) (Finset.mem_erase.mp ha).1
    let C := Finset.Colex.initSeg s
    have hpart := Finset.card_filter_add_card_filter_not (s := C) (fun t => x ∈ t)
    have hout_eq : (C.filter fun t => x ∉ t) = (Finset.Iio x).powersetCard (k + 1) := by
      ext t
      simp only [C, Finset.mem_filter, Finset.Colex.mem_initSeg, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hcard, hle⟩, hxt⟩
        refine ⟨?_, hcard.symm.trans hn⟩
        intro y hy
        have hyle := le_max_of_mem_initSeg hs (Finset.Colex.mem_initSeg.mpr ⟨hcard, hle⟩) y hy
        exact Finset.mem_Iio.mpr (lt_of_le_of_ne hyle fun e => hxt (e ▸ hy))
      · rintro ⟨hsub, hcard⟩
        have hxt : x ∉ t := fun hx => lt_irrefl x (Finset.mem_Iio.mp (hsub hx))
        refine ⟨⟨hn.trans hcard.symm, le_of_lt ?_⟩, hxt⟩
        rw [Finset.Colex.lt_iff_exists_filter_lt]
        refine ⟨x, Finset.mem_sdiff.mpr ⟨hxs, hxt⟩, ?_⟩
        have ht_emp : t.filter (fun a => x < a) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun a ha => not_lt_of_ge (Finset.mem_Iio.mp (hsub ha)).le
        have hs_emp : s.filter (fun a => x < a) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun a ha => not_lt_of_ge (Finset.le_max' s a ha)
        rw [ht_emp, hs_emp]
    have hin_eq : (C.filter fun t => x ∈ t) = (Finset.Colex.initSeg s').image (insert x) := by
      ext t
      simp only [C, Finset.mem_filter, Finset.Colex.mem_initSeg, Finset.mem_image]
      constructor
      · rintro ⟨⟨hcard, hle⟩, hxt⟩
        let t' := t.erase x
        have htx : ∀ a ∈ t', a < x := fun a ha =>
          lt_of_le_of_ne
            (le_max_of_mem_initSeg hs (Finset.Colex.mem_initSeg.mpr ⟨hcard, hle⟩) a (Finset.mem_of_mem_erase ha))
            (Finset.mem_erase.mp ha).1
        refine ⟨t', ⟨?_, ?_⟩, Finset.insert_erase hxt⟩
        · rw [hs'_card, Finset.card_erase_of_mem hxt, ← hcard, hn]; rfl
        · have hins_s : insert x s' = s := Finset.insert_erase hxs
          have hins_t : insert x t' = t := Finset.insert_erase hxt
          exact (toColex_insert_max_le hs'_lt htx).mp (by rw [hins_s, hins_t]; exact hle)
      · rintro ⟨t', ⟨hcard', hle'⟩, rfl⟩
        have htx : ∀ a ∈ t', a < x := by
          by_cases hs'ne : s'.Nonempty
          · intro a ha
            have hle_m := le_max_of_mem_initSeg hs'ne (Finset.Colex.mem_initSeg.mpr ⟨hcard', hle'⟩) a ha
            exact lt_of_le_of_lt hle_m (hs'_lt _ (Finset.max'_mem s' hs'ne))
          · rw [Finset.not_nonempty_iff_eq_empty] at hs'ne
            have ht'_emp : t' = ∅ := Finset.card_eq_zero.mp (by rw [← hcard', hs'ne]; rfl)
            subst ht'_emp
            intro a ha; exact (Finset.notMem_empty a ha).elim
        have hx_not_t' : x ∉ t' := fun hx => lt_irrefl x (htx x hx)
        have hins_s : insert x s' = s := Finset.insert_erase hxs
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self x t'⟩
        · rw [← hins_s, Finset.card_insert_of_notMem (Finset.notMem_erase x s),
              Finset.card_insert_of_notMem hx_not_t', hcard']
        · rw [← hins_s]
          exact (toColex_insert_max_le hs'_lt htx).mpr hle'
    have hin_card : (C.filter fun t => x ∈ t).card = (Finset.Colex.initSeg s').card := by
      rw [hin_eq]
      apply Finset.card_image_of_injOn
      intro t₁ ht₁ t₂ ht₂ heq
      have hnot : ∀ t' ∈ Finset.Colex.initSeg s', x ∉ t' := by
        intro t' ht' hx
        by_cases hs'ne : s'.Nonempty
        · have h1 := le_max_of_mem_initSeg hs'ne ht' x hx
          exact not_lt_of_ge h1 (hs'_lt _ (Finset.max'_mem s' hs'ne))
        · rw [Finset.not_nonempty_iff_eq_empty] at hs'ne
          rw [Finset.Colex.mem_initSeg, hs'ne] at ht'
          have h0 : t' = ∅ := Finset.card_eq_zero.mp ht'.1.symm
          subst h0; exact Finset.notMem_empty x hx
      have h1 := congrArg (fun X => X.erase x) heq
      rwa [Finset.erase_insert (hnot t₁ ht₁), Finset.erase_insert (hnot t₂ ht₂)] at h1
    have hout_card : (C.filter fun t => x ∉ t).card = x.val.choose (k + 1) := by
      rw [hout_eq, Finset.card_powersetCard]
      have hIio : (Finset.Iio x).card = x.val := by simp
      rw [hIio]
    have hcolex_split : colexCard s = colexCard s' + x.val.choose (k + 1) := by
      unfold colexCard
      rw [← Finset.insert_erase hxs, Finset.sum_insert (Finset.notMem_erase x s)]
      have hfx : ((insert x s').filter (· ≤ x)).card = k + 1 := by
        rw [Finset.insert_erase hxs]
        have hall : s.filter (· ≤ x) = s :=
          Finset.filter_true_of_mem fun a ha => Finset.le_max' s a ha
        rw [hall, hn]
      have hfs' : ∑ a ∈ s', a.val.choose (((insert x s').filter (· ≤ a)).card) =
          ∑ a ∈ s', a.val.choose ((s'.filter (· ≤ a)).card) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hax : ¬ (x ≤ a) := not_le_of_gt (hs'_lt a ha)
        have hf_eq : (insert x s').filter (· ≤ a) = s'.filter (· ≤ a) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hb, hba⟩
            · exact (hax hba).elim
            · exact ⟨hb, hba⟩
          · rintro ⟨hb, hba⟩
            exact ⟨Or.inr hb, hba⟩
        rw [hf_eq]
      rw [hfx, hfs']
      omega
    have hih := ih s' hs'_card
    change C.card = colexCard s
    omega

theorem shadow_card_ge_of_colex_witness {m r k c v : ℕ}
    (s : Finset (Fin m)) (hr : s.card = r) (hk : k < r)
    (hc : colexCard s ≤ c)
    (hv : v ≤ colexCard (K5.Shadow.dropMin k s))
    (𝒜 : Finset (Finset (Fin m)))
    (h𝒜 : (𝒜 : Set (Finset (Fin m))).Sized r) (hcard : c ≤ 𝒜.card) :
    v ≤ (Finset.shadow^[k] 𝒜).card := by
  rw [← initSeg_card_eq_colexCard s] at hc
  rw [← initSeg_card_eq_colexCard (K5.Shadow.dropMin k s)] at hv
  exact K5.Shadow.shadow_card_ge_of_witness s hr hk hc hv 𝒜 h𝒜 hcard

def validColexWitnesses {m : ℕ} (r k : ℕ) : List (ℕ × ℕ) → List (Finset (Fin m)) → Bool
  | [], [] => true
  | (c, v) :: jrest, s :: srest =>
    decide (s.card = r) &&
    decide (colexCard s ≤ c) &&
    decide (v ≤ colexCard (K5.Shadow.dropMin k s)) &&
    validColexWitnesses r k jrest srest
  | _, _ => false

theorem evalJumps_colex_sound {m r k : ℕ} (hk : k < r) :
    ∀ (J : List (ℕ × ℕ)) (W : List (Finset (Fin m))),
      validColexWitnesses r k J W = true →
      ∀ (𝒜 : Finset (Finset (Fin m))), (𝒜 : Set (Finset (Fin m))).Sized r →
        K5.Shadow.evalJumps J 𝒜.card ≤ (Finset.shadow^[k] 𝒜).card
  | [], [], _, _, _ => Nat.zero_le _
  | [], _ :: _, h, _, _ => by simp [validColexWitnesses] at h
  | _ :: _, [], h, _, _ => by simp [validColexWitnesses] at h
  | (c, v) :: jrest, s :: srest, hval, 𝒜, h𝒜 => by
    simp only [validColexWitnesses, Bool.and_eq_true, decide_eq_true_eq] at hval
    rcases hval with ⟨⟨⟨hr, hc⟩, hv⟩, hrest⟩
    simp only [K5.Shadow.evalJumps]
    split_ifs with hle
    · exact shadow_card_ge_of_colex_witness s hr hk hc hv 𝒜 h𝒜 hle
    · exact evalJumps_colex_sound hk jrest srest hrest 𝒜 h𝒜

end K5.Shadow
