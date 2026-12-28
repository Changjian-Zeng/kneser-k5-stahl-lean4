import K5.Prefix
import K5.Credit
import K5.RestrictEleven

/-!
# Prefix costs on restricted ground sets

All counts below are taken after the ground set has been restricted.
This allows a four-point core to cost at most eight on twelve points,
and at most nine on thirteen points. The two local four-color estimates
are explicit hypotheses.
-/

namespace K5.Prefix

open Finset

variable {n t m d r : ℕ} {w : PointWeight n} {P : PaletteAssignment n t}

def Unit12 : Prop :=
  ∀ (x : Fin 12) (Q : PaletteAssignment 12 4), Separated Q →
    33 ≤ shortfall (weightedDemand 1 (fun i => if i = x then 1 else 0)) Q

def Four13 : Prop :=
  ∀ Q : PaletteAssignment 13 4, Separated Q →
    22 ≤ shortfall (weightedDemand 1 (fun _ => 0)) Q ∧
    ∀ J : Finset (Fin 13), J.card = 4 →
      20 ≤ ∑ A : Vertex 13, (if J ⊆ A.val then 0 else 1 - (Q A).card)

def costOn (P : PaletteAssignment n t) (z : Fin t → Fin n) (c : Fin t) (e : Fin m ↪ Fin n) :=
  ((univ : ColorFamily m).filter fun A => c ∈ P (liftVertex e A) ∧
    z c ∉ (liftVertex e A).val).card

def Restricted (P : PaletteAssignment n t) (z : Fin t → Fin n) (p : Fin t → ℕ) :=
  ∀ (m : ℕ), 10 ≤ m → m ≤ 12 → ∀ (e : Fin m ↪ Fin n) c, min 126 (costOn P z c e) ≤ p c

def Restricted13 (P : PaletteAssignment n t) (z : Fin t → Fin n) (p : Fin t → ℕ) :=
  ∀ (m : ℕ), 10 ≤ m → m ≤ 13 → ∀ (e : Fin m ↪ Fin n) c, min 126 (costOn P z c e) ≤ p c

theorem costOn_le (P : PaletteAssignment n t) (z : Fin t → Fin n) (c : Fin t)
    (e : Fin m ↪ Fin n) : costOn P z c e ≤ exceptions P z c := by
  unfold costOn exceptions
  rw [← card_map (f := liftVertex e)]
  apply card_le_card
  intro A ha
  obtain ⟨B,hb,rfl⟩ := mem_map.mp ha
  have hc := (mem_filter.mp hb).2
  exact mem_filter.mpr ⟨(mem_colorClass_iff _ _ _).mpr hc.1,hc.2⟩

theorem costOn_core (P : PaletteAssignment n t) (z : Fin t → Fin n) (c : Fin t)
    (e : Fin m ↪ Fin n) {J : Finset (Fin n)} (hJ : J.card = 4)
    (hcore : ∀ A ∈ colorClass P c, z c ∉ A.val → J ⊆ A.val) :
    costOn P z c e ≤ m - 4 := by
  refine le_trans ?_ (Credit.core_count J hJ e)
  unfold costOn
  rw [card_filter]
  refine sum_le_sum fun A _ => ?_
  split
  next h =>
    rw [ite_eq_left (hcore _ ((mem_colorClass_iff _ _ _).mpr h.1) h.2)]
  next => exact Nat.zero_le _

private theorem transfer {z : Fin t → Fin n} {p : Fin t → ℕ} {k : ℕ}
    (hk : k ≤ 126) {e : Fin m ↪ Fin n} {H : Finset (Fin t)}
    (hpr : ∀ c, min 126 (costOn P z c e) ≤ p c)
    (h : k ≤ ∑ c ∈ H, costOn P z c e) : k ≤ ∑ c ∈ H,p c := by
  by_contra! hlt
  have hle : (∑ c ∈ H, costOn P z c e) ≤ ∑ c ∈ H,p c := by
    refine sum_le_sum fun c hc => ?_
    have := single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) hc
    have := hpr c
    omega
  omega

private theorem local_charge (hp : Separated P) (hm : 10 ≤ m) (e : Fin m ↪ Fin n)
    (z : Fin t → Fin n) (c : Fin t) :
    count P e c ≤ costOn P z c e + (if z c ∈ univ.map e then (m-1).choose 4 else 0) := by
  split
  · exact (ekr hp hm e c).trans (Nat.le_add_left _ _)
  rename_i h
  rw [Nat.add_zero]
  apply card_le_card
  intro A ha
  exact mem_filter.mpr ⟨mem_univ _,(mem_colorClass_iff _ _ _).mp (mem_filter.mp ha).2,
    fun hz => h (map_subset_map.mpr (subset_univ A.val) hz)⟩

private theorem local_incidence (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (hm : 10 ≤ m) (e : Fin m ↪ Fin n) (H : Finset (Fin t)) (z : Fin t → Fin n)
    {L : ℕ} (hl : ∀ c ∉ H, count P e c ≤ L) :
    m.choose 5 + (m-1).choose 4 * (∑ i,w (e i)) ≤
      (∑ c ∈ H, costOn P z c e) + (m-1).choose 4 * (∑ i, load H z (e i)) +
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
  have h1 := sum_le_sum (s := H) (f := count P e) (fun c _ => local_charge hp hm e z c)
  rw [sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_comm,
    ← sum_card_fiberwise_eq_card_filter H (univ.map e) z,sum_map] at h1
  have h2 := sum_le_sum (s := Hᶜ) (g := fun _ => L) (f := count P e)
    fun c hc => hl c (mem_compl.mp hc)
  rw [sum_const,Nat.nsmul_eq_mul,card_compl,Fintype.card_fin] at h2
  exact hq.trans ((sum_add_sum_compl H (count P e)).symm.le.trans (Nat.add_le_add h1 h2))

theorem ten_price (hn : 13 ≤ n) (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (hH : t = H.card+1)
    (p : Fin t → ℕ) (hpr : Restricted P z p) : 126 ≤ ∑ c ∈ H, p c := by
  obtain ⟨e,he⟩ := paid (m:=10) (by omega) H z hw (by omega)
  refine transfer (by decide) (hpr _ (by decide) (by decide) e) ?_
  have hi := local_incidence hp hz (by decide) e H z
    (L:=126) (fun c _ => (ekr hp (by decide) e c).trans (by decide))
  rw [show Nat.choose 10 5 = 252 by decide,show Nat.choose (10-1) 4 = 126 by decide] at hi
  omega

theorem eleven_price (hn : 13 ≤ n) (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (hH : t = H.card+2)
    (p : Fin t → ℕ) (hpr : Restricted P z p)
    (hl : ∀ c ∉ H, ∀ x, 3 ≤ ((colorClass P c).filter fun A => x ∉ A.val).card) :
    60 ≤ ∑ c ∈ H,p c := by
  obtain ⟨e,he⟩ := paid (m:=11) (by omega) H z hw (by omega)
  refine transfer (by decide) (hpr _ (by decide) (by decide) e) ?_
  have hi := local_incidence hp hz (by decide) e H z (L:=201)
    (fun c h => restriction_eleven (by omega) e _ (colorClass_isIntersecting P hp c) (hl c h))
  rw [show Nat.choose 11 5 = 462 by decide,show Nat.choose (11-1) 4 = 210 by decide] at hi
  omega

private theorem retain (H : Finset (Fin t)) (hH : t = H.card+r) :
    ∃ g : Fin r ↪ Fin t, removed g = H := by
  obtain ⟨g,hg⟩ := embed (S:=Hᶜ) (m:=r) (by rw [card_compl,Fintype.card_fin]; omega)
  exact ⟨g,by ext; simp [removed,hg]⟩

private def marks (P : PaletteAssignment n t) (z : Fin t → Fin n) (H : Finset (Fin t))
    (B : Vertex n) := (H.filter fun c => c ∈ P B ∧ z c ∉ B.val).card

private theorem marks_sum (P : PaletteAssignment n t) (z : Fin t → Fin n)
    (H : Finset (Fin t)) (e : Fin m ↪ Fin n) :
    (∑ A : Vertex m, marks P z H (liftVertex e A)) = ∑ c ∈ H, costOn P z c e := by
  simp only [marks,costOn,card_filter]
  rw [sum_comm]

private theorem charge_vertex {v : PointWeight m} {e : Fin m ↪ Fin n}
    {g : Fin r ↪ Fin t} {z : Fin t → Fin n}
    (hz : shortfall (weightedDemand 1 w) P = 0) (hf : Fits w v e g z) (A : Vertex m) :
    weightedDemand 1 v A - (restrictPalette P e g A).card ≤
      marks P z (removed g) (liftVertex e A) := by
  let B := liftVertex e A
  let X := (restrictPalette P e g A).map g
  let Y := (removed g).filter fun c => z c ∈ B.val
  let Z := (removed g).filter fun c => c ∈ P B ∧ z c ∉ B.val
  have sub : P B ⊆ X ∪ Y ∪ Z := by
    intro c hc
    by_cases hm : c ∈ univ.map g
    · obtain ⟨j,_,rfl⟩ := mem_map.mp hm
      exact mem_union_left _ (mem_union_left _
        (mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩))
    have hr : c ∈ removed g := mem_sdiff.mpr ⟨mem_univ _,hm⟩
    by_cases h : z c ∈ B.val
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,h⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hr,hc,h⟩)
  have hl : (P B).card ≤ X.card + Y.card + Z.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  unfold X at hl
  rw [card_map] at hl
  have hb := single_le_sum (f := fun B => weightedDemand 1 w B - (P B).card)
    (fun _ _ => Nat.zero_le _) (mem_univ B)
  have hB := Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero (hb.trans hz.le))
  have hd : weightedDemand 1 v A + Y.card ≤ weightedDemand 1 w B := hf.demand 1 A
  change _ ≤ Z.card
  omega

private theorem board_shortfall (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (e : Fin m ↪ Fin n)
    {g : Fin r ↪ Fin t} (hg : removed g = H) (v : PointWeight m)
    (he : ∀ i, v i + load H z (e i) ≤ w (e i)) :
    shortfall (weightedDemand 1 v) (restrictPalette P e g) ≤ ∑ c ∈ H,costOn P z c e := by
  have hf : Fits w v e g z := by intro i; rw [hg]; exact he i
  rw [← marks_sum,← hg]
  exact sum_le_sum fun A _ => charge_vertex hz hf A

theorem twelve_price (hn : 13 ≤ n) (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (hH : t = H.card+3)
    (p : Fin t → ℕ) (hpr : Restricted P z p) (ho : Omissions 42) :
    42 ≤ ∑ c ∈ H,p c := by
  rcases select (m:=11) (by omega) (load H z) w with ⟨e,he⟩ | ⟨e,he⟩
  · obtain ⟨g,hg⟩ := retain H hH
    refine transfer (by decide) (hpr _ (by decide) (by decide) e) ?_
    exact (ho _ (hp.restrict e g)).trans
      (board_shortfall hz H z e hg (fun _ => 0) (by simpa using he))
  · refine transfer (by decide) (hpr _ (by decide) (by decide) e) ?_
    rw [hw,load_sum] at he
    have hi := local_incidence hp hz (by decide) e H z
      (L:=210) (fun c _ => (ekr hp (by decide) e c).trans (by decide))
    rw [show Nat.choose 11 5 = 462 by decide,show Nat.choose (11-1) 4 = 210 by decide] at hi
    omega

private theorem extend_zero (ht : t = n-9+d) (hn : 13 ≤ n)
    (hw : (∑ i,w i) = d) (H : Finset (Fin t)) (hH : t = H.card+4)
    (z : Fin t → Fin n) (e : Fin 12 ↪ Fin n) (he : ∀ i, load H z (e i) = w (e i)) :
    ∃ f : Fin 13 ↪ Fin n, ∀ i, load H z (f i) ≤ w (f i) := by
  let S := univ.map e
  have hs : S.card = 12 := by simp [S]
  have ha : ∀ i ∈ S, load H z i = w i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact he j
  obtain ⟨x,hx,hx'⟩ : ∃ x ∉ S, load H z x ≤ w x := by
    by_contra! h
    unfold PointWeight at w
    have hle : (∑ i ∈ Sᶜ,(w i + 1)) ≤ ∑ i ∈ Sᶜ,load H z i :=
      sum_le_sum fun i hi => h i (mem_compl.mp hi)
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,card_compl,Fintype.card_fin,hs] at hle
    have hl := sum_add_sum_compl S (load H z)
    rw [load_sum,sum_congr rfl ha] at hl
    change (∑ i ∈ S,w i) + (∑ i ∈ Sᶜ,load H z i) = H.card at hl
    have hw' : (∑ i ∈ S,w i) + (∑ i ∈ Sᶜ,w i) = d := by rw [sum_add_sum_compl,hw]
    omega
  obtain ⟨f,hf⟩ := embed (S:=insert x S) (m:=13) (by rw [card_insert_of_notMem hx,hs])
  refine ⟨f,?_⟩
  intro i
  have hi : f i ∈ insert x S := hf ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  rcases mem_insert.mp hi with hi | hi
  · rw [hi]; exact hx'
  · exact (ha _ hi).le

/-- A prefix leaving four colors must spend at least 33 on some eleven-
or twelve-point restriction, or admit a fully paid thirteen-point board. -/
private theorem paid_thirteen (hn : 13 ≤ n) (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (hH : t = H.card+4) (h12 : Unit12)
    (hsmall : ∀ m, 11 ≤ m → m ≤ 12 → ∀ e : Fin m ↪ Fin n,
      (∑ c ∈ H,costOn P z c e) < 33) :
    ∃ e : Fin 13 ↪ Fin n, ∀ i, load H z (e i) ≤ w (e i) := by
  rcases select (m:=11) (by omega) (load H z) w with ⟨e,he⟩ | ⟨e,he⟩
  · by_cases h : ∃ i, load H z (e i) < w (e i)
    · obtain ⟨i,hi⟩ := h
      obtain ⟨g,hg⟩ := retain H hH
      have hf : ∀ j, (if j = i then 1 else 0) + load H z (e j) ≤ w (e j) := by
        intro j
        split
        · subst j; omega
        · simpa using he j
      have hl := (h12 i _ (hp.restrict e g)).trans
        (board_shortfall hz H z e hg (fun j => if j = i then 1 else 0) hf)
      exact ((hsmall _ (by decide) (by decide) e).not_ge hl).elim
    · exact extend_zero ht hn hw H hH z e (fun i => (he i).antisymm
        (le_of_not_gt fun h' => h ⟨i,h'⟩))
  · rw [hw,load_sum] at he
    have hi := local_incidence hp hz (by decide) e H z
      (L:=210) (fun c _ => (ekr hp (by decide) e c).trans (by decide))
    rw [show Nat.choose 11 5 = 462 by decide,show Nat.choose (11-1) 4 = 210 by decide] at hi
    have := hsmall _ (by decide) (by decide) e
    omega

theorem four_price (hn : 13 ≤ n) (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (hH : t = H.card+4)
    (p : Fin t → ℕ) (hpr : Restricted13 P z p) (h12 : Unit12) (h13 : Four13) :
    22 ≤ ∑ c ∈ H,p c := by
  by_contra! h
  obtain ⟨e,he⟩ := paid_thirteen hn ht hw hp hz H z hH h12
    (fun m hm hu e => lt_of_not_ge fun h' => h.not_ge
      (transfer (by decide) (hpr m (by omega) (by omega) e)
        ((show 22 ≤ 33 by decide).trans h')))
  obtain ⟨g,hg⟩ := retain H hH
  refine h.not_ge (transfer (by decide) (hpr _ (by decide) (by decide) e) ?_)
  exact (h13 _ (hp.restrict e g)).1.trans
    (board_shortfall hz H z e hg (fun _ => 0) (by simpa using he))

theorem four_core (hn : 13 ≤ n) (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (hH : t = H.card+4)
    (p : Fin t → ℕ) (hpr : Restricted13 P z p) (h12 : Unit12) (h13 : Four13)
    {j : Fin t} (hj : j ∈ H) {J : Finset (Fin n)} (hJ : J.card = 4)
    (hcore : ∀ A ∈ colorClass P j, z j ∉ A.val → J ⊆ A.val) :
    20 ≤ ∑ c ∈ H.erase j,p c := by
  by_contra! h
  have hs (m : ℕ) (hm : 11 ≤ m) (hu : m ≤ 12) (e : Fin m ↪ Fin n) :
      (∑ c ∈ H,costOn P z c e) < 33 := by
    have hle : (∑ c ∈ H.erase j,costOn P z c e) < 20 :=
      lt_of_not_ge fun h' => h.not_ge (transfer (by decide) (hpr m (by omega) (by omega) e) h')
    have hc := costOn_core P z j e hJ hcore
    rw [← sum_erase_add H (fun c => costOn P z c e) hj]
    omega
  obtain ⟨e,he⟩ := paid_thirteen hn ht hw hp hz H z hH h12 hs
  obtain ⟨g,hg⟩ := retain H hH
  obtain ⟨K,hK,hsub⟩ := project_core e (by decide) hJ
  have hf : Fits w (fun _ => 0) e g z := by
    intro i
    rw [hg,Nat.zero_add]
    exact he i
  refine h.not_ge (transfer (by decide) (hpr _ (by decide) (by decide) e) ?_)
  rw [← marks_sum]
  refine ((h13 _ (hp.restrict e g)).2 K hK).trans (sum_le_sum fun A _ => ?_)
  split
  · exact Nat.zero_le _
  rename_i hk
  have hc := charge_vertex hz hf A
  rw [hg] at hc
  simp only [weightedDemand,sum_const_zero,Nat.add_zero] at hc
  have hh : marks P z H (liftVertex e A) = marks P z (H.erase j) (liftVertex e A) := by
    apply congrArg Finset.card
    ext c
    simp only [mem_filter,mem_erase]
    refine ⟨fun h => ⟨⟨?_,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    intro heq
    subst c
    exact hk (hsub A (hcore _ ((mem_colorClass_iff _ _ _).mpr h.2.1) h.2.2))
  exact hc.trans_eq hh

theorem all_exceptions (P : PaletteAssignment n t) (z : Fin t → Fin n) :
    Restricted13 P z (exceptions P z) :=
  fun _ _ _ e c => (min_le_right _ _).trans (costOn_le P z c e)

/-- A prefix leaving four colors cannot have only twenty-one exceptions. -/
theorem four_exceptions (hn : 13 ≤ n) (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (hH : t = H.card+4)
    (h12 : Unit12) (h13 : Four13) (h : (∑ c ∈ H,exceptions P z c) ≤ 21) : False := by
  have := four_price hn ht hw hp hz H z hH _ (all_exceptions P z) h12 h13
  omega

/-- If one class has a common four-set off its center, the other
classes in the prefix must contribute at least twenty exceptions. -/
theorem four_exceptions_core (hn : 13 ≤ n) (ht : t = n-9+d) (hw : (∑ i,w i) = d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (H : Finset (Fin t)) (z : Fin t → Fin n) (hH : t = H.card+4)
    (h12 : Unit12) (h13 : Four13) {j : Fin t} (hj : j ∈ H)
    {J : Finset (Fin n)} (hJ : J.card = 4)
    (hcore : ∀ A ∈ colorClass P j, z j ∉ A.val → J ⊆ A.val)
    (h : (∑ c ∈ H.erase j,exceptions P z c) ≤ 19) : False := by
  have := four_core hn ht hw hp hz H z hH _ (all_exceptions P z) h12 h13 hj hJ hcore
  omega

end K5.Prefix
