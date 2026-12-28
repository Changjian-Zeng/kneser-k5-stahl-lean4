import K5.Schrijver.CubicalTucker

namespace K5.Schrijver

/-!
# Discrete Newton–Gale Alternating Subsequences & Cyclic Stable Sets

Provides the second purely discrete integer pillar for Schrijver's theorem (`SG(n, k)` chromatic
lower bound), using **zero** real numbers, **zero** trigonometry, and **zero** topology:

1. **Alternating Subsequence to Disjoint Opposite-Sign Cyclic-Stable `k`-Sets
   (`both_cyclic_stable_of_alt`)**:
   Any vector `X : Fin n → ℤ` admitting a strictly increasing index subsequence of length `2 * k`
   with alternating strict signs contains a cyclic-stable `k`-set in `{i : 0 < X i}` **and** a
   cyclic-stable `k`-set in `{i : X i < 0}` (even positions avoid `n - 1`, odd positions avoid `0`,
   and consecutive positions of the same parity are separated by at least one index of the
   opposite parity).
2. **Discrete Newton Binomial Basis & Rolle Forward-Difference Induction
   (`newton_gale_alt_subseq`)**:
   Evaluates `evalNewton u i = ∑_{r=0}^m u_r * C(i, r)` over `ℤ`. By Pascal's identity,
   `evalNewton u (i + 1) - evalNewton u i = evalNewton (u ∘ Fin.succ) i`, yielding an explicit
   boundary radius `galeRadius m n M` beyond which `threshVec u M` is guaranteed to possess an
   alternating subsequence of length `n - m`.
-/

/-! ## Section 1: Cyclic-Stable Subsets of `Fin n` from `2k` Alternating Indices -/

/-- Standard cyclic stability on `Fin n`: no two elements are adjacent along the `n`-cycle
`0 - 1 - ... - (n - 1) - 0`. This is the cyclic condition used by `K5.stableBoard`. -/
def IsCyclicStable {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i.val + 1 ≠ j.val ∧ (i.val + 1 = n → j.val ≠ 0)

private def evenIdxEmb {k n : ℕ} (_hk : 2 * k ≤ n) (idx : Fin (2 * k) → Fin n)
    (hmono : StrictMono idx) : Fin k ↪ Fin n where
  toFun a := idx ⟨2 * a.val, by omega⟩
  inj' a b hab := by
    have heq := congrArg Fin.val (hmono.injective hab)
    dsimp only at heq
    exact Fin.ext (by omega)

@[simp]
private theorem evenIdxEmb_apply {k n : ℕ} (hk : 2 * k ≤ n) (idx : Fin (2 * k) → Fin n)
    (hmono : StrictMono idx) (a : Fin k) :
    evenIdxEmb hk idx hmono a = idx ⟨2 * a.val, by omega⟩ := rfl

private def oddIdxEmb {k n : ℕ} (_hk : 2 * k ≤ n) (idx : Fin (2 * k) → Fin n)
    (hmono : StrictMono idx) : Fin k ↪ Fin n where
  toFun a := idx ⟨2 * a.val + 1, by omega⟩
  inj' a b hab := by
    have heq := congrArg Fin.val (hmono.injective hab)
    dsimp only at heq
    exact Fin.ext (by omega)

@[simp]
private theorem oddIdxEmb_apply {k n : ℕ} (hk : 2 * k ≤ n) (idx : Fin (2 * k) → Fin n)
    (hmono : StrictMono idx) (a : Fin k) :
    oddIdxEmb hk idx hmono a = idx ⟨2 * a.val + 1, by omega⟩ := rfl

private theorem evenIdx_cyclicStable {k n : ℕ} (hk : 2 * k ≤ n) (idx : Fin (2 * k) → Fin n)
    (hmono : StrictMono idx) :
    IsCyclicStable (Finset.univ.map (evenIdxEmb hk idx hmono)) := by
  intro x hx y hy
  rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, _, rfl⟩
  rw [evenIdxEmb_apply, evenIdxEmb_apply]
  constructor
  · by_cases hab : a.val < b.val
    · have h1 : (⟨2 * a.val, by omega⟩ : Fin (2 * k)) < ⟨2 * a.val + 1, by omega⟩ := by
        change 2 * a.val < 2 * a.val + 1; omega
      have h2 : (⟨2 * a.val + 1, by omega⟩ : Fin (2 * k)) < ⟨2 * b.val, by omega⟩ := by
        change 2 * a.val + 1 < 2 * b.val; omega
      have hm1 : (idx ⟨2 * a.val, by omega⟩).val < (idx ⟨2 * a.val + 1, by omega⟩).val := hmono h1
      have hm2 : (idx ⟨2 * a.val + 1, by omega⟩).val < (idx ⟨2 * b.val, by omega⟩).val := hmono h2
      omega
    · have hle : (⟨2 * b.val, by omega⟩ : Fin (2 * k)) ≤ ⟨2 * a.val, by omega⟩ := by
        change 2 * b.val ≤ 2 * a.val; omega
      have hm : (idx ⟨2 * b.val, by omega⟩).val ≤ (idx ⟨2 * a.val, by omega⟩).val :=
        hmono.monotone hle
      omega
  · intro hlast
    have h1 : (⟨2 * a.val, by omega⟩ : Fin (2 * k)) < ⟨2 * a.val + 1, by omega⟩ := by
      change 2 * a.val < 2 * a.val + 1; omega
    have hm1 : (idx ⟨2 * a.val, by omega⟩).val < (idx ⟨2 * a.val + 1, by omega⟩).val := hmono h1
    have hlt_n := (idx ⟨2 * a.val + 1, by omega⟩).isLt
    omega

private theorem oddIdx_cyclicStable {k n : ℕ} (hk : 2 * k ≤ n) (idx : Fin (2 * k) → Fin n)
    (hmono : StrictMono idx) :
    IsCyclicStable (Finset.univ.map (oddIdxEmb hk idx hmono)) := by
  intro x hx y hy
  rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, _, rfl⟩
  rw [oddIdxEmb_apply, oddIdxEmb_apply]
  constructor
  · by_cases hab : a.val < b.val
    · have h1 : (⟨2 * a.val + 1, by omega⟩ : Fin (2 * k)) < ⟨2 * a.val + 2, by omega⟩ := by
        change 2 * a.val + 1 < 2 * a.val + 2; omega
      have h2 : (⟨2 * a.val + 2, by omega⟩ : Fin (2 * k)) < ⟨2 * b.val + 1, by omega⟩ := by
        change 2 * a.val + 2 < 2 * b.val + 1; omega
      have hm1 : (idx ⟨2 * a.val + 1, by omega⟩).val < (idx ⟨2 * a.val + 2, by omega⟩).val :=
        hmono h1
      have hm2 : (idx ⟨2 * a.val + 2, by omega⟩).val < (idx ⟨2 * b.val + 1, by omega⟩).val :=
        hmono h2
      omega
    · have hle : (⟨2 * b.val + 1, by omega⟩ : Fin (2 * k)) ≤ ⟨2 * a.val + 1, by omega⟩ := by
        change 2 * b.val + 1 ≤ 2 * a.val + 1; omega
      have hm : (idx ⟨2 * b.val + 1, by omega⟩).val ≤ (idx ⟨2 * a.val + 1, by omega⟩).val :=
        hmono.monotone hle
      omega
  · intro _
    have := b.isLt
    have h0 : (⟨0, by omega⟩ : Fin (2 * k)) < ⟨2 * b.val + 1, by omega⟩ := by
      change 0 < 2 * b.val + 1; omega
    have hm0 : (idx ⟨0, by omega⟩).val < (idx ⟨2 * b.val + 1, by omega⟩).val := hmono h0
    omega

/-- **Theorem A**: Any vector `X : Fin n → ℤ` with `2 * k` strictly increasing indices of
alternating strict signs simultaneously contains a cyclic-stable `k`-set where `X > 0` and a
cyclic-stable `k`-set where `X < 0`. -/
theorem both_cyclic_stable_of_alt {k n : ℕ} (h2k : 2 * k ≤ n) (X : Fin n → ℤ)
    (ε : Bool) (idx : Fin (2 * k) → Fin n) (hmono : StrictMono idx)
    (halt : ∀ t : Fin (2 * k),
      if (t.val % 2 = 0) = ε then 0 < X (idx t) else X (idx t) < 0) :
    (∃ S : Finset (Fin n), S.card = k ∧ IsCyclicStable S ∧ ∀ i ∈ S, 0 < X i) ∧
    (∃ T : Finset (Fin n), T.card = k ∧ IsCyclicStable T ∧ ∀ i ∈ T, X i < 0) := by
  let Seven := Finset.univ.map (evenIdxEmb h2k idx hmono)
  let Sodd := Finset.univ.map (oddIdxEmb h2k idx hmono)
  have hce : Seven.card = k := by simp [Seven]
  have hco : Sodd.card = k := by simp [Sodd]
  have hse : IsCyclicStable Seven := evenIdx_cyclicStable h2k idx hmono
  have hso : IsCyclicStable Sodd := oddIdx_cyclicStable h2k idx hmono
  cases ε
  · refine ⟨⟨Sodd, hco, hso, ?_⟩, ⟨Seven, hce, hse, ?_⟩⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      rw [oddIdxEmb_apply]
      have ht := halt ⟨2 * a.val + 1, by omega⟩
      have hmod : ¬ ((2 * a.val + 1) % 2 = 0) := by omega
      simpa [hmod] using ht
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      rw [evenIdxEmb_apply]
      have ht := halt ⟨2 * a.val, by omega⟩
      have hmod : (2 * a.val) % 2 = 0 := by omega
      simpa [hmod] using ht
  · refine ⟨⟨Seven, hce, hse, ?_⟩, ⟨Sodd, hco, hso, ?_⟩⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      rw [evenIdxEmb_apply]
      have ht := halt ⟨2 * a.val, by omega⟩
      have hmod : (2 * a.val) % 2 = 0 := by omega
      simpa [hmod] using ht
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      rw [oddIdxEmb_apply]
      have ht := halt ⟨2 * a.val + 1, by omega⟩
      have hmod : ¬ ((2 * a.val + 1) % 2 = 0) := by omega
      simpa [hmod] using ht

/-! ## Section 2: Integer Newton Binomial Polynomials & Discrete Rolle Induction -/

/-- Integer linear combination of binomial basis polynomials `C(i, 0), ..., C(i, m)`. -/
def evalNewton {m : ℕ} (u : Fin (m + 1) → ℤ) (i : ℕ) : ℤ :=
  ∑ r : Fin (m + 1), u r * (i.choose r.val : ℤ)

theorem evalNewton_neg {m : ℕ} (u : Fin (m + 1) → ℤ) (i : ℕ) :
    evalNewton (fun r => -u r) i = -evalNewton u i := by
  simp only [evalNewton, neg_mul, Finset.sum_neg_distrib]

private theorem sum_fin_succ {m : ℕ} (f : Fin (m + 2) → ℤ) :
    (∑ r : Fin (m + 2), f r) = f 0 + ∑ r : Fin (m + 1), f r.succ := by
  let emb : Fin (m + 1) ↪ Fin (m + 2) := ⟨Fin.succ, Fin.succ_injective _⟩
  have huniv : (Finset.univ : Finset (Fin (m + 2))) =
      insert (0 : Fin (m + 2)) ((Finset.univ : Finset (Fin (m + 1))).map emb) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
    exact Fin.cases (Or.inl rfl) (fun y => Or.inr ⟨y, rfl⟩) x
  have hnot : (0 : Fin (m + 2)) ∉ (Finset.univ : Finset (Fin (m + 1))).map emb := by
    simp [emb, Fin.succ_ne_zero]
  rw [huniv, Finset.sum_insert hnot, Finset.sum_map]
  rfl

/-- Pascal forward-difference identity: `Δ(evalNewton u)(i) = evalNewton (u ∘ Fin.succ) i`. -/
theorem evalNewton_succ_sub {m : ℕ} (u : Fin (m + 2) → ℤ) (i : ℕ) :
    evalNewton u (i + 1) - evalNewton u i = evalNewton (fun r : Fin (m + 1) => u r.succ) i := by
  unfold evalNewton
  rw [sum_fin_succ, sum_fin_succ]
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Fin.val_succ]
  rw [show (u 0 + ∑ x : Fin (m + 1), u x.succ * ((i + 1).choose (x.val + 1) : ℤ)) -
      (u 0 + ∑ x : Fin (m + 1), u x.succ * (i.choose (x.val + 1) : ℤ)) =
      ∑ x : Fin (m + 1), (u x.succ * ((i + 1).choose (x.val + 1) : ℤ) -
        u x.succ * (i.choose (x.val + 1) : ℤ)) by
    rw [Finset.sum_sub_distrib]; ring]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Nat.choose_succ_succ i r.val]
  push_cast
  ring

/-- `ℓ_∞`-Lipschitz bound on `{0, ..., n - 1}`: unit-step coefficient perturbations change
`evalNewton · i` by at most `∑_{r=0}^m C(n - 1, r)`. -/
theorem evalNewton_sub_le {m n : ℕ} (u v : Fin (m + 1) → ℤ)
    (hadj : ∀ r : Fin (m + 1), (u r - v r).natAbs ≤ 1)
    {i : ℕ} (hi : i < n) :
    evalNewton u i - evalNewton v i ≤ ∑ r : Fin (m + 1), ((n - 1).choose r.val : ℤ) := by
  unfold evalNewton
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← sub_mul]
  have hch : (i.choose r.val : ℤ) ≤ ((n - 1).choose r.val : ℤ) :=
    Int.ofNat_le.mpr (Nat.choose_le_choose r.val (by omega))
  have hnn : (0 : ℤ) ≤ (i.choose r.val : ℤ) := Int.natCast_nonneg _
  have hd := hadj r
  have hcases : u r - v r = -1 ∨ u r - v r = 0 ∨ u r - v r = 1 := by omega
  rcases hcases with h | h | h <;> rw [h] <;> omega

/-- Alternating sign `(-1)^i` over `ℤ`. -/
def altSign (i : ℕ) : ℤ :=
  if i % 2 = 0 then 1 else -1

/-- Thresholded alternating evaluation vector `X_u(i) ∈ {-1, 0, +1}` with margin `M`. -/
def threshVec {m : ℕ} (u : Fin (m + 1) → ℤ) (M : ℤ) (i : ℕ) : ℤ :=
  let v := evalNewton u i
  if M < v then altSign i
  else if v < -M then -altSign i
  else 0

theorem threshVec_neg {m : ℕ} (u : Fin (m + 1) → ℤ) {M : ℤ} (hM : 0 ≤ M) (i : ℕ) :
    threshVec (fun r => -u r) M i = -threshVec u M i := by
  unfold threshVec
  dsimp only
  rw [evalNewton_neg]
  split_ifs <;> omega

/-- Sum of upper binomial coefficients `∑_{r=0}^{m'} C(n - 1, r + 1)`. -/
def tailChooseSum (m' n : ℕ) : ℕ :=
  ∑ r : Fin (m' + 1), (n - 1).choose (r.val + 1)

/-- Explicit recursive cube radius guaranteeing `n - m` alternating positions of `threshVec u M`. -/
def galeRadius : ℕ → ℕ → ℕ → ℕ
  | 0, _, M => M + 1
  | m' + 1, n, M =>
      M + 1 + galeRadius m' (n - 1) (2 * M) * (tailChooseSum m' n + 1)

theorem galeRadius_pos (m n M : ℕ) : 1 ≤ galeRadius m n M := by
  cases m with
  | zero => simp [galeRadius]
  | succ m' => simp [galeRadius]; omega

private theorem const_sign_alt_subseq {m n L : ℕ} (hLn : L ≤ n)
    (u : Fin (m + 1) → ℤ) {M : ℤ} (hM : 0 ≤ M)
    (hconst : (∀ i < n, M < evalNewton u i) ∨ (∀ i < n, evalNewton u i < -M)) :
    ∃ (ε : Bool) (idx : Fin L → Fin n),
      StrictMono idx ∧
      ∀ t : Fin L,
        if (t.val % 2 = 0) = ε then
          0 < threshVec u M (idx t).val
        else
          threshVec u M (idx t).val < 0 := by
  let idx : Fin L → Fin n := fun t => ⟨t.val, by omega⟩
  have hmono : StrictMono idx := fun a b hab => hab
  rcases hconst with hpos | hneg
  · refine ⟨true, idx, hmono, fun t => ?_⟩
    have hv : M < evalNewton u t.val := hpos t.val (by omega)
    unfold threshVec altSign
    dsimp only [idx]
    simp only [hv, ↓reduceIte]
    by_cases hev : t.val % 2 = 0 <;> simp [hev]
  · refine ⟨false, idx, hmono, fun t => ?_⟩
    have hv : evalNewton u t.val < -M := hneg t.val (by omega)
    have hnot : ¬ (M < evalNewton u t.val) := by omega
    unfold threshVec altSign
    dsimp only [idx]
    simp only [hnot, hv, ↓reduceIte]
    by_cases hev : t.val % 2 = 0 <;> simp [hev]

private theorem step_pick_neg {m' : ℕ} (u : Fin (m' + 2) → ℤ) {M : ℤ} (hM : 0 ≤ M) (j : ℕ)
    (hdiff : 0 < threshVec (fun r : Fin (m' + 1) => u r.succ) (2 * M) j) :
    ∃ p : ℕ, (p = j ∨ p = j + 1) ∧ threshVec u M p < 0 := by
  have hpas := evalNewton_succ_sub u j
  let a := evalNewton u j
  let b := evalNewton u (j + 1)
  have hba : evalNewton (fun r : Fin (m' + 1) => u r.succ) j = b - a := hpas.symm
  unfold threshVec altSign at hdiff
  dsimp only at hdiff
  rw [hba] at hdiff
  by_cases hj : j % 2 = 0
  · have hj1 : ¬ ((j + 1) % 2 = 0) := by omega
    have hgt2 : 2 * M < b - a := by
      split_ifs at hdiff <;> omega
    by_cases hb : M < b
    · refine ⟨j + 1, Or.inr rfl, ?_⟩
      unfold threshVec altSign; dsimp only
      change (if M < b then if (j + 1) % 2 = 0 then (1 : ℤ) else -1 else _) < 0
      simp only [hb, hj1, ↓reduceIte]; decide
    · refine ⟨j, Or.inl rfl, ?_⟩
      have ha : a < -M := by omega
      have hna : ¬ (M < a) := by omega
      unfold threshVec altSign; dsimp only
      change (if M < a then _ else if a < -M then -(if j % 2 = 0 then (1 : ℤ) else -1) else 0) < 0
      simp only [hna, ha, hj, ↓reduceIte]; decide
  · have hj1 : (j + 1) % 2 = 0 := by omega
    have hlt2 : b - a < -(2 * M) := by
      split_ifs at hdiff <;> omega
    by_cases hb : b < -M
    · refine ⟨j + 1, Or.inr rfl, ?_⟩
      have hnb : ¬ (M < b) := by omega
      unfold threshVec altSign; dsimp only
      change (if M < b then _ else if b < -M then -(if (j + 1) % 2 = 0 then (1 : ℤ) else -1) else 0) < 0
      simp only [hnb, hb, hj1, ↓reduceIte]; decide
    · refine ⟨j, Or.inl rfl, ?_⟩
      have ha : M < a := by omega
      unfold threshVec altSign; dsimp only
      change (if M < a then if j % 2 = 0 then (1 : ℤ) else -1 else _) < 0
      simp only [ha, hj, ↓reduceIte]; decide

private theorem step_pick_pos {m' : ℕ} (u : Fin (m' + 2) → ℤ) {M : ℤ} (hM : 0 ≤ M) (j : ℕ)
    (hdiff : threshVec (fun r : Fin (m' + 1) => u r.succ) (2 * M) j < 0) :
    ∃ p : ℕ, (p = j ∨ p = j + 1) ∧ 0 < threshVec u M p := by
  have hneg : 0 < threshVec (fun r : Fin (m' + 1) => (-u r.succ)) (2 * M) j := by
    rw [threshVec_neg (fun r : Fin (m' + 1) => u r.succ) (by omega) j]
    omega
  obtain ⟨p, hp, hlt⟩ := step_pick_neg (fun r => -u r) hM j hneg
  rw [threshVec_neg u hM p] at hlt
  exact ⟨p, hp, by omega⟩

/-- **Theorem B**: For any `u : Fin (m + 1) → ℤ` on or outside the boundary of
`[-galeRadius m n M, galeRadius m n M]^{m+1}`, the thresholded alternating evaluation vector
`threshVec u M` possesses a strictly increasing alternating-sign subsequence of length `L = n - m`. -/
theorem newton_gale_alt_subseq :
    ∀ (m : ℕ) {n L : ℕ} (_hL : L + m = n) (M : ℕ)
      (u : Fin (m + 1) → ℤ),
      (∃ r : Fin (m + 1), galeRadius m n M ≤ (u r).natAbs) →
      ∃ (ε : Bool) (idx : Fin L → Fin n),
        StrictMono idx ∧
        ∀ t : Fin L,
          if (t.val % 2 = 0) = ε then
            0 < threshVec u (M : ℤ) (idx t).val
          else
            threshVec u (M : ℤ) (idx t).val < 0 := by
  intro m
  induction m with
  | zero =>
    intro n L hL M u ⟨r₀, hr₀⟩
    have hr0_eq : r₀ = 0 := Fin.ext (by have := r₀.isLt; omega)
    rw [hr0_eq] at hr₀
    simp only [galeRadius] at hr₀
    have heval : ∀ i : ℕ, evalNewton u i = u 0 := by
      intro i
      unfold evalNewton
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext x; simp [Fin.eq_zero x]
      rw [huniv, Finset.sum_singleton]
      simp
    refine const_sign_alt_subseq (by omega) u (Int.natCast_nonneg M) ?_
    by_cases hu0 : 0 ≤ u 0
    · left; intro i _; rw [heval i]; omega
    · right; intro i _; rw [heval i]; omega
  | succ m' ih =>
    intro n L hL M u ⟨r₀, hr₀⟩
    by_cases hL0 : L = 0
    · subst hL0
      exact ⟨true, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    · let u' : Fin (m' + 1) → ℤ := fun r => u r.succ
      let B₁ : ℕ := galeRadius m' (n - 1) (2 * M)
      by_cases hex : ∃ r : Fin (m' + 1), B₁ ≤ (u' r).natAbs
      · have hL' : L + m' = n - 1 := by omega
        obtain ⟨ε', idx', hmono', halt'⟩ := ih hL' (2 * M) u' hex
        have hstep : ∀ t : Fin L,
            ∃ p : ℕ, ((p = (idx' t).val ∨ p = (idx' t).val + 1) ∧
              if (t.val % 2 = 0) = (!ε') then
                0 < threshVec u (M : ℤ) p
              else
                threshVec u (M : ℤ) p < 0) := by
          intro t
          have ht' := halt' t
          rw [Nat.cast_mul, Nat.cast_ofNat] at ht'
          by_cases hcond : (t.val % 2 = 0) = ε'
          · simp only [hcond, ↓reduceIte] at ht'
            have hcond2 : ¬ ((t.val % 2 = 0) = (!ε')) := by
              cases ε' <;> simp_all
            obtain ⟨p, hp, hneg⟩ := step_pick_neg u (Int.natCast_nonneg M) (idx' t).val ht'
            exact ⟨p, hp, by simp only [hcond2, ↓reduceIte]; exact hneg⟩
          · simp only [hcond, ↓reduceIte] at ht'
            have hcond2 : (t.val % 2 = 0) = (!ε') := by
              by_cases hev : t.val % 2 = 0 <;> cases ε' <;> simp_all
            obtain ⟨p, hp, hpos⟩ := step_pick_pos u (Int.natCast_nonneg M) (idx' t).val ht'
            exact ⟨p, hp, by simp only [hcond2, ↓reduceIte]; exact hpos⟩
        choose p hp_mem hp_sign using hstep
        have hp_lt_n : ∀ t : Fin L, p t < n := by
          intro t
          have hlt := (idx' t).isLt
          rcases hp_mem t with h | h <;> omega
        let idx : Fin L → Fin n := fun t => ⟨p t, hp_lt_n t⟩
        have hconsec : ∀ s : ℕ, (hs : s + 1 < L) → p ⟨s, by omega⟩ < p ⟨s + 1, hs⟩ := by
          intro s hs
          let t₁ : Fin L := ⟨s, by omega⟩
          let t₂ : Fin L := ⟨s + 1, hs⟩
          have hij : (idx' t₁).val < (idx' t₂).val :=
            hmono' (show t₁ < t₂ by change s < s + 1; omega)
          have hle : p t₁ ≤ p t₂ := by
            rcases hp_mem t₁ with h1 | h1 <;> rcases hp_mem t₂ with h2 | h2 <;> omega
          have hne : p t₁ ≠ p t₂ := by
            intro heq
            have hs1 := hp_sign t₁
            have hs2 := hp_sign t₂
            change (if (s % 2 = 0) = (!ε') then _ else _) at hs1
            change (if ((s + 1) % 2 = 0) = (!ε') then _ else _) at hs2
            rw [heq] at hs1
            by_cases hev : s % 2 = 0
            · have hodd : ¬ ((s + 1) % 2 = 0) := by omega
              cases ε' <;> simp [hev, hodd] at hs1 hs2 <;> omega
            · have hev1 : (s + 1) % 2 = 0 := by omega
              cases ε' <;> simp [hev, hev1] at hs1 hs2 <;> omega
          change p t₁ < p t₂
          omega
        have hmono : StrictMono idx := by
          intro a b hab
          have hab_val : a.val < b.val := hab
          by_cases h1 : a.val + 1 = b.val
          · have hb_eq : b = ⟨a.val + 1, by omega⟩ := Fin.ext h1.symm
            rw [hb_eq]
            exact hconsec a.val (by omega)
          · let mid : Fin L := ⟨a.val + 1, by omega⟩
            have hm1 : (idx' a).val < (idx' mid).val :=
              hmono' (show a < mid by change a.val < a.val + 1; omega)
            have hm2 : (idx' mid).val < (idx' b).val :=
              hmono' (show mid < b by change a.val + 1 < b.val; omega)
            change p a < p b
            rcases hp_mem a with ha | ha <;> rcases hp_mem b with hb | hb <;> omega
        exact ⟨!ε', idx, hmono, hp_sign⟩
      · push Not at hex
        have hr0_zero : r₀ = 0 := by
          by_contra hne0
          have hv_ne0 : r₀.val ≠ 0 := fun h => hne0 (Fin.ext h)
          let r₁ : Fin (m' + 1) := ⟨r₀.val - 1, by have := r₀.isLt; omega⟩
          have hr_eq : r₁.succ = r₀ := Fin.ext (by dsimp [r₁]; omega)
          have hlt : (u r₀).natAbs < galeRadius m' (n - 1) (2 * M) := by
            rw [← hr_eq]; exact hex r₁
          simp only [galeRadius] at hr₀
          have hB_le : galeRadius m' (n - 1) (2 * M) ≤
              galeRadius m' (n - 1) (2 * M) * (tailChooseSum m' n + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
        rw [hr0_zero] at hr₀
        simp only [galeRadius] at hr₀
        change M + 1 + B₁ * (tailChooseSum m' n + 1) ≤ (u 0).natAbs at hr₀
        have htail_bnd : ∀ i < n,
            -((B₁ * tailChooseSum m' n : ℕ) : ℤ) ≤
              (∑ r : Fin (m' + 1), u r.succ * (i.choose (r.val + 1) : ℤ)) ∧
            (∑ r : Fin (m' + 1), u r.succ * (i.choose (r.val + 1) : ℤ)) ≤
              ((B₁ * tailChooseSum m' n : ℕ) : ℤ) := by
          intro i hi
          have hsum_eq : ((B₁ * tailChooseSum m' n : ℕ) : ℤ) =
              ∑ r : Fin (m' + 1), (B₁ : ℤ) * ((n - 1).choose (r.val + 1) : ℤ) := by
            unfold tailChooseSum
            push_cast
            rw [Finset.mul_sum]
          rw [hsum_eq, ← Finset.sum_neg_distrib]
          constructor
          · refine Finset.sum_le_sum fun r _ => ?_
            have hu_neg_le : -u r.succ ≤ (B₁ : ℤ) := by
              have : (u r.succ).natAbs < B₁ := hex r
              omega
            have hch_le : (i.choose (r.val + 1) : ℤ) ≤ ((n - 1).choose (r.val + 1) : ℤ) :=
              Int.ofNat_le.mpr (Nat.choose_le_choose _ (by omega))
            have hch_nn : (0 : ℤ) ≤ (i.choose (r.val + 1) : ℤ) := Int.natCast_nonneg _
            have hB_nn : (0 : ℤ) ≤ (B₁ : ℤ) := Int.natCast_nonneg _
            have hmul := (mul_le_mul_of_nonneg_right hu_neg_le hch_nn).trans
              (mul_le_mul_of_nonneg_left hch_le hB_nn)
            rw [neg_mul] at hmul
            exact neg_le.mp hmul
          · refine Finset.sum_le_sum fun r _ => ?_
            have hu_le : u r.succ ≤ (B₁ : ℤ) := by
              have : (u r.succ).natAbs < B₁ := hex r
              omega
            have hch_le : (i.choose (r.val + 1) : ℤ) ≤ ((n - 1).choose (r.val + 1) : ℤ) :=
              Int.ofNat_le.mpr (Nat.choose_le_choose _ (by omega))
            have hch_nn : (0 : ℤ) ≤ (i.choose (r.val + 1) : ℤ) := Int.natCast_nonneg _
            have hB_nn : (0 : ℤ) ≤ (B₁ : ℤ) := Int.natCast_nonneg _
            exact (mul_le_mul_of_nonneg_right hu_le hch_nn).trans
              (mul_le_mul_of_nonneg_left hch_le hB_nn)
        have hsplit : ∀ i : ℕ,
            evalNewton u i = u 0 + ∑ r : Fin (m' + 1), u r.succ * (i.choose (r.val + 1) : ℤ) := by
          intro i
          unfold evalNewton
          rw [sum_fin_succ]
          simp
        refine const_sign_alt_subseq (by omega) u (Int.natCast_nonneg M) ?_
        by_cases hu0 : 0 ≤ u 0
        · left
          intro i hi
          rw [hsplit i]
          have hb := (htail_bnd i hi).1
          have hB1 : (B₁ * tailChooseSum m' n : ℕ) ≤ B₁ * (tailChooseSum m' n + 1) :=
            Nat.mul_le_mul_left B₁ (by omega)
          omega
        · right
          intro i hi
          rw [hsplit i]
          have hb := (htail_bnd i hi).2
          have hB1 : (B₁ * tailChooseSum m' n : ℕ) ≤ B₁ * (tailChooseSum m' n + 1) :=
            Nat.mul_le_mul_left B₁ (by omega)
          omega

end K5.Schrijver
