import K5.Core.Basic

namespace K5.Cap

def swapVertex {k : ℕ} (i j : Fin k) (A : Vertex k) : Vertex k :=
  ⟨A.val.map (Equiv.swap i j).toEmbedding, by rw [Finset.card_map, A.property]⟩

@[simp]
theorem swapVertex_involutive {k : ℕ} (i j : Fin k) (A : Vertex k) :
    swapVertex i j (swapVertex i j A) = A := by
  apply Subtype.ext
  ext x
  simp [swapVertex]

theorem swapVertex_injective {k : ℕ} (i j : Fin k) :
    Function.Injective (swapVertex i j) := by
  intro A B h
  have := congrArg (swapVertex i j) h
  simpa using this

theorem mem_swapVertex_iff {k : ℕ} (i j : Fin k) (A : Vertex k) (x : Fin k) :
    x ∈ (swapVertex i j A).val ↔ Equiv.swap i j x ∈ A.val := by
  change x ∈ A.val.map (Equiv.swap i j).toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change Equiv.swap i j (Equiv.swap i j y) ∈ A.val
    simpa using hy
  · intro hx
    exact ⟨Equiv.swap i j x, hx, by change Equiv.swap i j (Equiv.swap i j x) = x; simp⟩

theorem disjoint_swapVertex_iff {k : ℕ} (i j : Fin k) (A B : Vertex k) :
    Disjoint (swapVertex i j A).val (swapVertex i j B).val ↔ Disjoint A.val B.val :=
  Finset.disjoint_map (Equiv.swap i j).toEmbedding

theorem swapVertex_val_eq_insert_erase {k : ℕ} {i j : Fin k} {A : Vertex k}
    (hj : j ∈ A.val) (hi : i ∉ A.val) :
    (swapVertex i j A).val = insert i (A.val.erase j) := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  ext x
  rw [mem_swapVertex_iff, Finset.mem_insert, Finset.mem_erase]
  by_cases hxi : x = i
  · subst hxi
    simp [Equiv.swap_apply_left, hj]
  · by_cases hxj : x = j
    · subst hxj
      simp [Equiv.swap_apply_right, hij.symm, hi]
    · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
      simp [hxi, hxj]

/-! ## Section 2: `(i, j)`-Shifting Operator and Basic Invariants -/

def shiftMember {k : ℕ} (i j : Fin k) (F : ColorFamily k) (A : Vertex k) : Vertex k :=
  if j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F then swapVertex i j A else A

theorem shiftMember_pos {k : ℕ} {i j : Fin k} {F : ColorFamily k} {A : Vertex k}
    (h : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F) :
    shiftMember i j F A = swapVertex i j A := by
  unfold shiftMember
  split_ifs
  rfl

theorem shiftMember_neg {k : ℕ} {i j : Fin k} {F : ColorFamily k} {A : Vertex k}
    (h : ¬ (j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F)) :
    shiftMember i j F A = A := by
  unfold shiftMember
  split_ifs
  rfl

def shiftFamily {k : ℕ} (i j : Fin k) (F : ColorFamily k) : ColorFamily k :=
  F.image (shiftMember i j F)

theorem shiftMember_injOn {k : ℕ} (i j : Fin k) (F : ColorFamily k) :
    Set.InjOn (shiftMember i j F) ↑F := by
  intro A hA B hB heq
  have hA' : A ∈ F := hA
  have hB' : B ∈ F := hB
  by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
  · rw [shiftMember_pos cA] at heq
    by_cases cB : j ∈ B.val ∧ i ∉ B.val ∧ swapVertex i j B ∉ F
    · rw [shiftMember_pos cB] at heq
      exact swapVertex_injective i j heq
    · rw [shiftMember_neg cB] at heq
      exact (cA.2.2 (heq ▸ hB')).elim
  · rw [shiftMember_neg cA] at heq
    by_cases cB : j ∈ B.val ∧ i ∉ B.val ∧ swapVertex i j B ∉ F
    · rw [shiftMember_pos cB] at heq
      exact (cB.2.2 (heq.symm ▸ hA')).elim
    · rw [shiftMember_neg cB] at heq
      exact heq

theorem shiftFamily_card {k : ℕ} (i j : Fin k) (F : ColorFamily k) :
    (shiftFamily i j F).card = F.card :=
  Finset.card_image_of_injOn (shiftMember_injOn i j F)

/-! ## Section 3: Fiberwise Membership in `shiftFamily i j F` -/

theorem mem_shiftFamily_neither {k : ℕ} {i j : Fin k} (F : ColorFamily k)
    {X : Vertex k} (hi : i ∉ X.val) (hj : j ∉ X.val) :
    X ∈ shiftFamily i j F ↔ X ∈ F := by
  unfold shiftFamily
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hAF, hAX⟩
    by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
    · rw [shiftMember_pos cA] at hAX
      have hiX : i ∈ X.val := by
        rw [← hAX, mem_swapVertex_iff, Equiv.swap_apply_left]
        exact cA.1
      exact (hi hiX).elim
    · rw [shiftMember_neg cA] at hAX
      exact hAX ▸ hAF
  · intro hXF
    refine ⟨X, hXF, shiftMember_neg fun h => hj h.1⟩

theorem mem_shiftFamily_both {k : ℕ} {i j : Fin k} (F : ColorFamily k)
    {X : Vertex k} (hi : i ∈ X.val) (hj : j ∈ X.val) :
    X ∈ shiftFamily i j F ↔ X ∈ F := by
  unfold shiftFamily
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hAF, hAX⟩
    by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
    · rw [shiftMember_pos cA] at hAX
      have hjX : i ∈ A.val := by
        have := hj
        rwa [← hAX, mem_swapVertex_iff, Equiv.swap_apply_right] at this
      exact (cA.2.1 hjX).elim
    · rw [shiftMember_neg cA] at hAX
      exact hAX ▸ hAF
  · intro hXF
    refine ⟨X, hXF, shiftMember_neg fun h => h.2.1 hi⟩

theorem mem_shiftFamily_right_only {k : ℕ} {i j : Fin k} (F : ColorFamily k)
    {X : Vertex k} (hi : i ∉ X.val) (hj : j ∈ X.val) :
    X ∈ shiftFamily i j F ↔ X ∈ F ∧ swapVertex i j X ∈ F := by
  unfold shiftFamily
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hAF, hAX⟩
    by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
    · rw [shiftMember_pos cA] at hAX
      have hiX : i ∈ X.val := by
        rw [← hAX, mem_swapVertex_iff, Equiv.swap_apply_left]
        exact cA.1
      exact (hi hiX).elim
    · rw [shiftMember_neg cA] at hAX
      subst hAX
      refine ⟨hAF, ?_⟩
      by_contra hnot
      exact cA ⟨hj, hi, hnot⟩
  · rintro ⟨hXF, hswapF⟩
    exact ⟨X, hXF, shiftMember_neg fun h => h.2.2 hswapF⟩

theorem mem_shiftFamily_left_only {k : ℕ} {i j : Fin k} (F : ColorFamily k)
    {X : Vertex k} (hi : i ∈ X.val) (hj : j ∉ X.val) :
    X ∈ shiftFamily i j F ↔ X ∈ F ∨ swapVertex i j X ∈ F := by
  unfold shiftFamily
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hAF, hAX⟩
    by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
    · rw [shiftMember_pos cA] at hAX
      right
      rw [← hAX, swapVertex_involutive]
      exact hAF
    · rw [shiftMember_neg cA] at hAX
      left
      exact hAX ▸ hAF
  · intro hor
    by_cases hXF : X ∈ F
    · exact ⟨X, hXF, shiftMember_neg fun h => hj h.1⟩
    · rcases hor with hXF' | hswapF
      · exact (hXF hXF').elim
      · refine ⟨swapVertex i j X, hswapF, ?_⟩
        have hj' : j ∈ (swapVertex i j X).val := by
          rw [mem_swapVertex_iff, Equiv.swap_apply_right]; exact hi
        have hi' : i ∉ (swapVertex i j X).val := by
          rw [mem_swapVertex_iff, Equiv.swap_apply_left]; exact hj
        have hnot' : swapVertex i j (swapVertex i j X) ∉ F := by
          rw [swapVertex_involutive]; exact hXF
        rw [shiftMember_pos ⟨hj', hi', hnot'⟩, swapVertex_involutive]

/-! ## Section 4: Intersection Preservation, Weight Decrease, and `outside` Monotonicity -/

theorem shiftFamily_isIntersecting {k : ℕ} (i j : Fin k)
    (F : ColorFamily k) (hint : IsIntersecting F) :
    IsIntersecting (shiftFamily i j F) := by
  have hno_disj_F : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A.val B.val := by
    intro A hA B hB hd
    have heq := hint hA hB hd
    subst heq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.val.card by rw [A.property]; decide)
    exact Finset.disjoint_left.mp hd hx hx
  intro X Y hX hY hd
  exfalso
  -- Helper: if X ∉ F and X ∈ shiftFamily i j F, then i ∈ X.val, j ∉ X.val, and swapVertex i j X ∈ F
  have hnew : ∀ Z ∈ shiftFamily i j F, Z ∉ F →
      i ∈ Z.val ∧ j ∉ Z.val ∧ swapVertex i j Z ∈ F := by
    intro Z hZ hZF
    obtain ⟨A, hAF, hAZ⟩ := Finset.mem_image.mp hZ
    by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
    · rw [shiftMember_pos cA] at hAZ
      have hiZ : i ∈ Z.val := by
        rw [← hAZ, mem_swapVertex_iff, Equiv.swap_apply_left]; exact cA.1
      have hjZ : j ∉ Z.val := by
        rw [← hAZ, mem_swapVertex_iff, Equiv.swap_apply_right]; exact cA.2.1
      have hswZ : swapVertex i j Z ∈ F := by
        rw [← hAZ, swapVertex_involutive]; exact hAF
      exact ⟨hiZ, hjZ, hswZ⟩
    · rw [shiftMember_neg cA] at hAZ
      exact (hZF (hAZ ▸ hAF)).elim
  -- Helper: when one member Z is new (Z ∉ F) and the other W ∈ F is disjoint from Z
  have hone_new : ∀ Z W : Vertex k,
      Z ∈ shiftFamily i j F → Z ∉ F → W ∈ shiftFamily i j F → W ∈ F →
      Disjoint Z.val W.val → False := by
    intro Z W hZ hZF hW hWF hdZW
    obtain ⟨hiZ, hjZ, hswZ⟩ := hnew Z hZ hZF
    have hiW : i ∉ W.val := Finset.disjoint_left.mp hdZW hiZ
    by_cases hjW : j ∈ W.val
    · have hswW : swapVertex i j W ∈ F :=
        ((mem_shiftFamily_right_only F hiW hjW).mp hW).2
      have hd_sw : Disjoint (swapVertex i j Z).val (swapVertex i j W).val :=
        (disjoint_swapVertex_iff i j Z W).mpr hdZW
      exact hno_disj_F _ hswZ _ hswW hd_sw
    · have hd_A : Disjoint (swapVertex i j Z).val W.val := by
        refine Finset.disjoint_left.mpr fun x hxA hxW => ?_
        have hxi : x ≠ i := fun h => hiW (h ▸ hxW)
        have hxj : x ≠ j := fun h => hjW (h ▸ hxW)
        rw [mem_swapVertex_iff, Equiv.swap_apply_of_ne_of_ne hxi hxj] at hxA
        exact Finset.disjoint_left.mp hdZW hxA hxW
      exact hno_disj_F _ hswZ _ hWF hd_A
  by_cases hXF : X ∈ F
  · by_cases hYF : Y ∈ F
    · exact hno_disj_F X hXF Y hYF hd
    · exact hone_new Y X hY hYF hX hXF hd.symm
  · by_cases hYF : Y ∈ F
    · exact hone_new X Y hX hXF hY hYF hd
    · obtain ⟨hiX, _, _⟩ := hnew X hX hXF
      obtain ⟨hiY, _, _⟩ := hnew Y hY hYF
      exact Finset.disjoint_left.mp hd hiX hiY

def vertexWeight {k : ℕ} (A : Vertex k) : ℕ :=
  ∑ x ∈ A.val, x.val

def familyWeight {k : ℕ} (F : ColorFamily k) : ℕ :=
  ∑ A ∈ F, vertexWeight A

theorem swapVertex_weight_lt {k : ℕ} {i j : Fin k} (hij : i < j)
    {A : Vertex k} (hj : j ∈ A.val) (hi : i ∉ A.val) :
    vertexWeight (swapVertex i j A) < vertexWeight A := by
  unfold vertexWeight
  rw [swapVertex_val_eq_insert_erase hj hi]
  have hi_er : i ∉ A.val.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hi_er]
  have heq := Finset.add_sum_erase A.val (fun x : Fin k => x.val) hj
  have hlt : i.val < j.val := hij
  omega

theorem shiftMember_weight_le {k : ℕ} {i j : Fin k} (hij : i < j)
    (F : ColorFamily k) (A : Vertex k) :
    vertexWeight (shiftMember i j F A) ≤ vertexWeight A := by
  by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
  · rw [shiftMember_pos cA]
    exact (swapVertex_weight_lt hij cA.1 cA.2.1).le
  · rw [shiftMember_neg cA]

theorem shiftFamily_weight_lt {k : ℕ} {i j : Fin k} (hij : i < j)
    (F : ColorFamily k) (hne : shiftFamily i j F ≠ F) :
    familyWeight (shiftFamily i j F) < familyWeight F := by
  unfold familyWeight shiftFamily
  rw [Finset.sum_image (shiftMember_injOn i j F)]
  have hex : ∃ A ∈ F, shiftMember i j F A ≠ A := by
    by_contra hall
    push Not at hall
    apply hne
    unfold shiftFamily
    ext X
    rw [Finset.mem_image]
    constructor
    · rintro ⟨A, hA, rfl⟩; rwa [hall A hA]
    · intro hX; exact ⟨X, hX, hall X hX⟩
  obtain ⟨A₀, hA₀, hne₀⟩ := hex
  have hlt₀ : vertexWeight (shiftMember i j F A₀) < vertexWeight A₀ := by
    by_cases cA : j ∈ A₀.val ∧ i ∉ A₀.val ∧ swapVertex i j A₀ ∉ F
    · rw [shiftMember_pos cA]
      exact swapVertex_weight_lt hij cA.1 cA.2.1
    · rw [shiftMember_neg cA] at hne₀
      exact (hne₀ rfl).elim
  exact Finset.sum_lt_sum (fun A _ => shiftMember_weight_le hij F A) ⟨A₀, hA₀, hlt₀⟩

theorem outside_le_shiftFamily_of_ne {k : ℕ} {i j x : Fin k} (hx : x ≠ i)
    (F : ColorFamily k) :
    (F.filter fun A => x ∉ A.val).card ≤
      ((shiftFamily i j F).filter fun A => x ∉ A.val).card := by
  apply Finset.card_le_card_of_injOn (shiftMember i j F)
  · intro A hA
    obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hAF, ?_⟩
    by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
    · rw [shiftMember_pos cA, mem_swapVertex_iff]
      have hxj : x ≠ j := fun h => hxA (h ▸ cA.1)
      rw [Equiv.swap_apply_of_ne_of_ne hx hxj]
      exact hxA
    · rw [shiftMember_neg cA]
      exact hxA
  · exact (shiftMember_injOn i j F).mono (Finset.filter_subset _ F)

/-! ## Section 5: Fully Left-Shifted Families -/

def IsLeftShifted {k : ℕ} (F : ColorFamily k) : Prop :=
  ∀ i j : Fin k, i < j → shiftFamily i j F = F

theorem mem_swap_of_shifted {k : ℕ} {F : ColorFamily k} (hsh : IsLeftShifted F)
    {i j : Fin k} (hij : i < j) {A : Vertex k} (hA : A ∈ F)
    (hj : j ∈ A.val) (hi : i ∉ A.val) :
    swapVertex i j A ∈ F := by
  by_contra hnot
  have hlt : vertexWeight (shiftMember i j F A) < vertexWeight A := by
    rw [shiftMember_pos ⟨hj, hi, hnot⟩]
    exact swapVertex_weight_lt hij hj hi
  have hsum_lt : familyWeight (shiftFamily i j F) < familyWeight F := by
    unfold familyWeight shiftFamily
    rw [Finset.sum_image (shiftMember_injOn i j F)]
    exact Finset.sum_lt_sum (fun B _ => shiftMember_weight_le hij F B) ⟨A, hA, hlt⟩
  rw [hsh i j hij] at hsum_lt
  exact Nat.lt_irrefl _ hsum_lt


end K5.Cap
