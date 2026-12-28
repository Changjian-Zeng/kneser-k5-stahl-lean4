import K5.TwelvePrefixes

/-!
# A lower bound on the exceptions in every prefix

On retaining ten or eleven points an incidence count bounds the
cost of replacing whole classes by stars. If a prefix leaves three
classes, one can instead retain twelve points on which all the
assigned stars are paid for.
-/

namespace K5.Prefix

open Finset

variable {n m t d : ℕ} {w : PointWeight n} {P : PaletteAssignment n t}

def load (H : Finset (Fin t)) (z : Fin t → Fin n) (x : Fin n) :=
  (H.filter fun c => z c = x).card

theorem load_sum (H : Finset (Fin t)) (z : Fin t → Fin n) :
    ∑ i, load H z i = H.card := by
  unfold load
  simpa using sum_card_fiberwise_eq_card_filter H univ z

theorem embed {S : Finset (Fin n)} (hs : S.card = m) :
    ∃ e : Fin m ↪ Fin n, univ.map e = S := by
  let E := (equivFinOfCardEq hs).symm
  let e : Fin m ↪ Fin n := ⟨fun i => (E i).val, fun _ _ h => E.injective (Subtype.ext h)⟩
  refine ⟨e,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (E i).property
  · rw [card_map, card_univ,Fintype.card_fin,hs]

/-- Either retain enough points with nonnegative balances, or gain one
unit for each deleted point by deleting only negative balances. -/
theorem select (hm : m ≤ n) (v : PointWeight n) (w : PointWeight n) :
    (∃ e : Fin (m+1) ↪ Fin n, ∀ i, v (e i) ≤ w (e i)) ∨
    ∃ e : Fin m ↪ Fin n, (∑ i, v (e i)) + (∑ i,w i) + (n-m) ≤
      (∑ i,w (e i)) + ∑ i,v i := by
  unfold PointWeight at w v
  let A : Finset (Fin n) := univ.filter fun i => v i ≤ w i
  by_cases h : m+1 ≤ A.card
  · obtain ⟨B,hb,hc⟩ := exists_subset_card_eq h
    obtain ⟨e,he⟩ := embed hc
    left
    exact ⟨e,fun i => (mem_filter.mp (hb (he ▸ mem_map.mpr ⟨i,mem_univ i,rfl⟩ :
      e i ∈ B))).2⟩
  right
  obtain ⟨B,hb,hc⟩ := exists_superset_card_eq (show A.card ≤ m by omega) (by simpa using hm)
  obtain ⟨e,he⟩ := embed hc
  have hle : (∑ i ∈ Bᶜ, (w i + 1)) ≤ ∑ i ∈ Bᶜ,v i := by
    refine sum_le_sum fun i hi => ?_
    by_contra! hbad
    exact mem_compl.mp hi (hb (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,card_compl,Fintype.card_fin,hc] at hle
  refine ⟨e,?_⟩
  rw [← sum_map,← sum_map (f:=w),he]
  have := sum_add_sum_compl B w
  have := sum_add_sum_compl B v
  omega

theorem paid (hm : m ≤ n) (H : Finset (Fin t)) (z : Fin t → Fin n)
    (hw : (∑ i, w i) = d) (hH : H.card = d + (n-m)) :
    ∃ e : Fin m ↪ Fin n, (∑ i, load H z (e i)) ≤ ∑ i,w (e i) := by
  rcases select hm (load H z) w with ⟨e,h⟩ | ⟨e,h⟩
  · let g := Fin.castLEEmb (show m ≤ m+1 by omega)
    exact ⟨g.trans e,sum_le_sum fun i _ => h (g i)⟩
  · rw [hw,load_sum,hH] at h
    exact ⟨e,by omega⟩

def count (P : PaletteAssignment n t) (e : Fin m ↪ Fin n) (c : Fin t) :=
  ((univ : ColorFamily m).filter fun A => liftVertex e A ∈ colorClass P c).card

theorem ekr (hp : Separated P) (hm : 10 ≤ m) (e : Fin m ↪ Fin n) (c : Fin t) :
    count P e c ≤ (m-1).choose 4 := by
  let Q : PaletteAssignment m t := fun A => P (liftVertex e A)
  have hq : Separated Q := fun _ _ h => hp ((disjoint_map e).mpr h)
  have heq : count P e c = (colorClass Q c).card := by
    simp [count,Q,colorClass]
  exact heq.le.trans (colorClass_card_le_erdos_ko_rado Q hq c (by omega))

private theorem charge (hp : Separated P) (hm : 10 ≤ m) (e : Fin m ↪ Fin n)
    (z : Fin t → Fin n) (c : Fin t) :
    count P e c ≤ exceptions P z c +
      (if z c ∈ univ.map e then (m-1).choose 4 else 0) := by
  split
  · exact (ekr hp hm e c).trans (Nat.le_add_left _ _)
  rename_i h
  have hs : (((univ : ColorFamily m).filter fun A => liftVertex e A ∈ colorClass P c).map
      (liftVertex e)) ⊆ (colorClass P c).filter fun A => z c ∉ A.val := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_map.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp hb).2,fun hz =>
      h (map_subset_map.mpr (subset_univ B.val) hz)⟩
  have := card_le_card hs
  rw [card_map] at this
  exact this

theorem incidence (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (hm : 10 ≤ m) (e : Fin m ↪ Fin n) (H : Finset (Fin t)) (z : Fin t → Fin n)
    {L : ℕ} (hl : ∀ c ∉ H, count P e c ≤ L) :
    m.choose 5 + (m-1).choose 4 * (∑ i,w (e i)) ≤
      (∑ c ∈ H, exceptions P z c) + (m-1).choose 4 * (∑ i, load H z (e i)) +
      (t-H.card)*L := by
  let Q : PaletteAssignment m t := fun A => P (liftVertex e A)
  let v : PointWeight m := fun i => w (e i)
  have hq : (∑ A, weightedDemand 1 v A) ≤ ∑ A, (Q A).card := by
    refine sum_le_sum fun A _ => ?_
    let B := liftVertex e A
    have hh := single_le_sum (f := fun B => weightedDemand 1 w B - (P B).card)
      (fun _ _ => Nat.zero_le _) (mem_univ B)
    have hb := Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero (hh.trans hz.le))
    unfold PointWeight at w
    change 1 + (A.val.map e).sum w ≤ _ at hb
    rw [sum_map] at hb
    exact hb
  have hc (c : Fin t) : (colorClass Q c).card = count P e c := by
    simp [count,Q,colorClass]
  rw [weightedDemand_sum_closed,← total_colorClass_card_eq_total_palette_card Q, Nat.mul_one] at hq
  simp_rw [hc] at hq
  have h1 := sum_le_sum (s := H) (f := count P e) (fun c _ => charge hp hm e z c)
  rw [sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_comm,
    ← sum_card_fiberwise_eq_card_filter H (univ.map e) z,sum_map] at h1
  have h2 := sum_le_sum (s := Hᶜ) (g := fun _ => L) (f := count P e)
    fun c hc => hl c (mem_compl.mp hc)
  rw [sum_const,Nat.nsmul_eq_mul,card_compl,Fintype.card_fin] at h2
  exact hq.trans ((sum_add_sum_compl H (count P e)).symm.le.trans (Nat.add_le_add h1 h2))

/-- The cost of all but a single class. -/
theorem ten (hn : 13 ≤ n) (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (hH : t = H.card+1) :
    126 ≤ ∑ c ∈ H, exceptions P z c := by
  obtain ⟨e,he⟩ := paid (m:=10) (by omega) H z hw (by omega)
  have hi := incidence hp hz (by decide) e H z
    (L:=126) (fun c _ => (ekr hp (by decide) e c).trans (by decide))
  rw [show Nat.choose 10 5 = 252 by decide,show Nat.choose (10-1) 4 = 126 by decide] at hi
  omega

/-- The cost of all but two classes, with a cap on every restriction
of the two retained classes. -/
theorem eleven (hn : 13 ≤ n) (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (hH : t = H.card+2)
    {L : ℕ} (hl : ∀ (e : Fin 11 ↪ Fin n) c, c ∉ H → count P e c ≤ L) :
    462 ≤ (∑ c ∈ H, exceptions P z c) + 2*L := by
  obtain ⟨e,he⟩ := paid (m:=11) (by omega) H z hw (by omega)
  have hi := incidence hp hz (by decide) e H z (hl e)
  rw [show Nat.choose 11 5 = 462 by decide,show Nat.choose (11-1) 4 = 210 by decide,
    show t-H.card = 2 by omega] at hi
  omega

def Omissions (k : ℕ) : Prop := ∀ Q : PaletteAssignment 12 3, Separated Q →
  k ≤ shortfall (weightedDemand 1 (fun _ => 0)) Q

/-- When deletion of all but three classes leaves some debt on twelve
points, the eleven-point estimate alone supplies the required lower bound. -/
theorem twelve {k : ℕ} (hk : k ≤ 42) (ho : Omissions k)
    (hn : 13 ≤ n) (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (hH : t = H.card+3) :
    k ≤ ∑ c ∈ H, exceptions P z c := by
  rcases select (m:=11) (by omega) (load H z) w with ⟨e,he⟩ | ⟨e,he⟩
  · obtain ⟨g,hg⟩ := embed (S:=Hᶜ) (m:=3) (by rw [card_compl,Fintype.card_fin]; omega)
    have hm : removed g = H := by ext; simp [removed,hg]
    have hf : Fits w (fun _ => 0) e g z := by
      intro i
      rw [hm,Nat.zero_add]
      exact he i
    have hl := (ho _ (hp.restrict e g)).trans (restrict_shortfall 1 P hf)
    rwa [hz,Nat.zero_add,hm] at hl
  · rw [hw,load_sum] at he
    have hi := incidence hp hz (by decide) e H z
      (L:=210) (fun c _ => (ekr hp (by decide) e c).trans (by decide))
    rw [show Nat.choose 11 5 = 462 by decide,show Nat.choose (11-1) 4 = 210 by decide] at hi
    omega

def CoreHoles : Prop := ∀ J : Finset (Fin 12), J.card = 4 →
  ∀ Q : PaletteAssignment 12 3, Separated Q →
  20 ≤ ∑ A : Vertex 12, (if J ⊆ A.val then 0 else 1 - (Q A).card)

theorem project_core (e : Fin m ↪ Fin n) (hm : 4 ≤ m) {J : Finset (Fin n)} (hJ : J.card = 4) :
    ∃ K : Finset (Fin m), K.card = 4 ∧ ∀ A, J ⊆ (liftVertex e A).val → K ⊆ A.val := by
  let T := univ.filter fun i => e i ∈ J
  have hs : T.map e ⊆ J := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2
  have ht : T.card ≤ 4 := by simpa [hJ] using card_le_card hs
  obtain ⟨K,hk,he⟩ := exists_superset_card_eq ht (by simpa using hm)
  refine ⟨K,he,?_⟩
  intro A ha
  change J ⊆ A.val.map e at ha
  have ht' : J ⊆ T.map e := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp (ha hx)
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have ke : T = K := eq_of_subset_of_card_le hk (by simpa [he,hJ] using card_le_card ht')
  rw [← ke]
  exact map_subset_map.mp (hs.trans ha)

private theorem core_charge (ho : CoreHoles) (hp : Separated P)
    (hz : shortfall (weightedDemand 1 w) P = 0)
    (e : Fin 12 ↪ Fin n) (H : Finset (Fin t)) (z : Fin t → Fin n)
    (hH : t = H.card+3) (he : ∀ i, load H z (e i) ≤ w (e i))
    {j : Fin t} {J : Finset (Fin n)} (hJ : J.card = 4)
    (hcore : ∀ A ∈ colorClass P j, z j ∉ A.val → J ⊆ A.val) :
    20 ≤ ∑ c ∈ H.erase j, exceptions P z c := by
  obtain ⟨K,hK,hpK⟩ := project_core e (by decide) hJ
  obtain ⟨g,hg⟩ := embed (S:=Hᶜ) (m:=3) (by rw [card_compl,Fintype.card_fin]; omega)
  have hm : removed g = H := by ext; simp [removed,hg]
  have hf : Fits w (fun _ => 0) e g z := by
    intro i
    rw [hm,Nat.zero_add]
    exact he i
  let Q := restrictPalette P e g
  let E := fun B : Vertex n => ((H.erase j).filter fun c => c ∈ P B ∧ z c ∉ B.val).card
  have cost (A : Vertex 12) :
      (if K ⊆ A.val then 0 else 1 - (Q A).card) ≤ E (liftVertex e A) := by
    split
    · exact Nat.zero_le _
    rename_i hk
    by_cases h : 1 ≤ (Q A).card
    · omega
    let B := liftVertex e A
    have hB := single_le_sum (f := fun B => weightedDemand 1 w B - (P B).card)
      (fun _ _ => Nat.zero_le _) (mem_univ B)
    have hb := Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero (hB.trans hz.le))
    have hfit := hf.demand 1 A
    rw [hm] at hfit
    have hpos : 1 ≤ weightedDemand 1 (fun _ => 0) A := Nat.le_add_right _ _
    have hcontra : ¬P B ⊆ H.filter (fun c => z c ∈ B.val) := by
      intro hs
      have hsub := card_le_card hs
      unfold B at *
      omega
    obtain ⟨c,hc,hc'⟩ := not_subset.mp hcontra
    have hin : c ∈ H := by
      by_contra hnot
      obtain ⟨i,_,rfl⟩ := mem_map.mp (hg.symm ▸ mem_compl.mpr hnot : c ∈ univ.map g)
      exact h (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hc⟩⟩)
    have hmiss : z c ∉ B.val := fun hx => hc' (mem_filter.mpr ⟨hin,hx⟩)
    have hne : c ≠ j := by
      intro hEq
      subst c
      exact hk (hpK A (hcore B ((mem_colorClass_iff P j B).mpr hc) hmiss))
    have hcost : 1 ≤ E B := card_pos.mpr ⟨c,
      mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hin⟩,hc,hmiss⟩⟩
    exact (Nat.sub_le 1 _).trans hcost
  refine (ho K hK Q (hp.restrict e g)).trans ((sum_le_sum (fun A _ => cost A)).trans ?_)
  rw [← sum_map]
  refine (sum_le_sum_of_subset (subset_univ _)).trans ?_
  unfold E exceptions colorClass
  simp only [filter_filter,card_filter]
  rw [sum_comm]

/-- If the off-center sets of one color share a four-set, omit its
exceptions from the count outside that four-set. -/
theorem core_contradiction (ho : CoreHoles) (hn : 16 ≤ n) (hu : n ≤ 18) (ht : t = n-9+14)
    (hw : (∑ i,w i) = 14) (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (hH : t = H.card+3)
    {j : Fin t} (hj : j ∈ H) (hprice : exceptions P z j ≤ n-4)
    (h1 : ∀ c ∈ H, c ≠ j → exceptions P z c ≤ 1)
    {J : Finset (Fin n)} (hJ : J.card = 4)
    (hcore : ∀ A ∈ colorClass P j, z j ∉ A.val → J ⊆ A.val) : False := by
  have hh := sum_le_sum (s:=H.erase j) (f:=exceptions P z) (g:=fun _ => 1)
    (fun c hc => h1 c (mem_of_mem_erase hc) (mem_erase.mp hc).1)
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one,card_erase_of_mem hj] at hh
  rcases select (m:=11) (by omega) (load H z) w with ⟨e,he⟩ | ⟨e,he⟩
  · have := core_charge ho hp hz e H z hH he hJ hcore
    omega
  · rw [hw,load_sum] at he
    have hi := incidence hp hz (by decide) e H z
      (L:=210) (fun c _ => (ekr hp (by decide) e c).trans (by decide))
    rw [show Nat.choose 11 5 = 462 by decide,show Nat.choose (11-1) 4 = 210 by decide] at hi
    have := sum_erase_add H (exceptions P z) hj
    omega

end K5.Prefix

