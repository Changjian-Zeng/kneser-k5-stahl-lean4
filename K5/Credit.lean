import K5.Weighted.Restriction

/-!
# Credits for four-point cores

A unit of credit pays one occurrence at each vertex containing a fixed
four-set. On every restriction to `m` points its total cost is at most
`m - 4`. We can therefore replace a list of cores by a function with
this hereditary bound. This also allows overlapping cores and repeated
credits at any vertex.
-/

namespace K5.Credit

variable {m n s t D c L L' a z : ℕ}

/-- The restriction bound used to account for at most `c` four-point cores. -/
def Admissible (C : Vertex n → ℕ) (c : ℕ) : Prop :=
  ∀ {m : ℕ} (e : Fin m ↪ Fin n), (∑ A : Vertex m, C (liftVertex e A)) ≤ c * (m - 4)

/-- Unpaid demand after counting the assigned colors and all credits. -/
def loss (s : ℕ) (w : PointWeight n) (P : PaletteAssignment n t) (C : Vertex n → ℕ) :=
  ∑ A, (weightedDemand s w A - ((P A).card + C A))

/-- A universal lower bound for credited shortfall. The order of the
parameters is base demand, ground size, color count, total point weight,
credit budget, and lower bound. -/
def Bound (s n t D c L : ℕ) : Prop :=
  ∀ (w : PointWeight n) (P : PaletteAssignment n t) (C : Vertex n → ℕ),
    (∑ i, w i) = D → Separated P → Admissible C c → L ≤ loss s w P C

theorem zero : Bound s n t D c 0 := by
  intro w P C hw hp hc
  exact Nat.zero_le _

theorem Bound.mono (h : Bound s n t D c L) (hle : L' ≤ L) : Bound s n t D c L' := by
  intro w P C hw hp hc
  exact hle.trans (h w P C hw hp hc)

theorem Bound.shortfall (h : Bound s n t D 0 L) (w : PointWeight n)
    (P : PaletteAssignment n t) (hw : (∑ i, w i) = D) (hp : Separated P) :
    L ≤ K5.shortfall (weightedDemand s w) P := by
  have hc : Admissible (fun _ : Vertex n => 0) 0 := by
    intro m e
    simp
  simpa [loss, K5.shortfall] using h w P (fun _ => 0) hw hp hc

variable {C : Vertex n → ℕ}

theorem Admissible.total (h : Admissible C c) : (∑ A, C A) ≤ c * (n-4) := by
  have he : ∀ A : Vertex n, liftVertex (Function.Embedding.refl (Fin n)) A = A := by
    intro A
    apply Subtype.ext
    simp [liftVertex]
  simpa only [he] using h (Function.Embedding.refl (Fin n))

theorem Admissible.restrict (h : Admissible C c) (e : Fin m ↪ Fin n) :
    Admissible (fun A => C (liftVertex e A)) c := by
  intro k f
  have he : ∀ A : Vertex k, liftVertex e (liftVertex f A) = liftVertex (f.trans e) A := by
    intro A
    apply Subtype.ext
    exact Finset.map_map _ _ _
  simpa only [he] using h (f.trans e)

/-- One four-set can be extended in at most `m-4` ways after restriction. -/
theorem core_count (I : Finset (Fin n)) (hI : I.card = 4) (e : Fin m ↪ Fin n) :
    (∑ A : Vertex m, if I ⊆ (liftVertex e A).val then 1 else 0) ≤ m-4 := by
  let U := Finset.univ.map e
  let V := Finset.univ.filter (fun A : Vertex m => I ⊆ (liftVertex e A).val)
  have hs : V.card = ∑ A : Vertex m, if I ⊆ (liftVertex e A).val then 1 else 0 := by
    unfold V
    rw [Finset.card_filter]
  rw [← hs]
  have hsub (A : Vertex m) : (liftVertex e A).val ⊆ U := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  by_cases hi : I ⊆ U
  · let T := (U.powersetCard 5).filter fun S => I ⊆ S
    have h : V.image (fun A => (liftVertex e A).val) ⊆ T := by
      intro S hS
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨hsub A,(liftVertex e A).property⟩,(Finset.mem_filter.mp hA).2⟩
    have hcard := Finset.card_le_card h
    rw [Finset.card_image_of_injective _ (show Function.Injective
      (fun A : Vertex m => (liftVertex e A).val) from
        fun _ _ hab => (liftVertex e).injective (Subtype.ext hab))] at hcard
    have ht : T.card = m-4 := by
      unfold T
      rw [Finset.card_filter_powersetCard_subset I U 5 hi (by omega)]
      simp [hI,U]
    exact hcard.trans ht.le
  · have hv : V = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro A ha
      exact hi (Finset.Subset.trans (Finset.mem_filter.mp ha).2 (hsub A))
    simp [hv]

theorem Admissible.add (h : Admissible C c) (I : Finset (Fin n)) (hI : I.card = 4) :
    Admissible (fun A => C A + if I ⊆ A.val then 1 else 0) (c+1) := by
  intro m e
  rw [Finset.sum_add_distrib, Nat.succ_mul]
  exact Nat.add_le_add (h e) (core_count I hI e)

/-- Incidence count with a common lower bound `z` on the deficits of the
color classes relative to a full star. -/
theorem incidence (w : PointWeight n) (P : PaletteAssignment n t)
    (hw : (∑ i, w i) = D) (hc : Admissible C c)
    (hcap : ∀ j, (colorClass P j).card + z ≤ (n-1).choose 4) :
    n.choose 5 * s + (n-1).choose 4 * D + t*z ≤
      t * (n-1).choose 4 + c*(n-4) + loss s w P C := by
  have hD : n.choose 5 * s + (n-1).choose 4 * D ≤
      (∑ A, (P A).card) + (∑ A, C A) + loss s w P C := by
    rw [← hw, ← weightedDemand_sum_closed]
    unfold loss
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => by omega
  have hsum : (∑ A, (P A).card) + t*z ≤ t * (n-1).choose 4 := by
    have h : (∑ j, ((colorClass P j).card + z)) ≤ ∑ _j : Fin t, (n-1).choose 4 :=
      Finset.sum_le_sum fun j _ => hcap j
    simpa [Finset.sum_add_distrib, total_colorClass_card_eq_total_palette_card] using h
  have ht := hc.total
  omega

/-- On ten points each complementary pair is short by one before credits. -/
theorem ten (ht : t+1 = 2*s + D) (hl : L ≤ 126 - 6*c) : Bound s 10 t D c L := by
  intro w P C hw hp hc
  have h := shortfall_capacity s w P hp (by decide)
  rw [show Nat.choose 10 5 = 252 by decide, show Nat.choose (10-1) 4 = 126 by decide,hw] at h
  have hk : K5.shortfall (weightedDemand s w) P ≤ loss s w P C + ∑ A, C A := by
    unfold K5.shortfall loss
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => by omega
  have hC := hc.total
  omega

private theorem keep_complement {u : ℕ} (H : Finset (Fin u)) (ht : u - H.card = t) :
    ∃ g : Fin t ↪ Fin u, removed g = H := by
  have he : Hᶜ.card = t := by rw [Finset.card_compl,Fintype.card_fin,ht]
  let E := (Finset.equivFinOfCardEq he).symm
  let g : Fin t ↪ Fin u := ⟨fun i => (E i).val, fun _ _ h => E.injective (Subtype.ext h)⟩
  have hr : Finset.univ.map g = Hᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
      exact (E k).property
    · rw [Finset.card_map, Finset.card_univ,Fintype.card_fin,he]
  refine ⟨g,?_⟩
  ext j
  simp [removed,hr]

/-- Withdraw a color and pay for its center with either one weight unit
or the deletion of the point. -/
private theorem payCenter (w : PointWeight n) (j : Fin t) (x : Fin n) :
    ∃ (m : ℕ) (e : Fin m ↪ Fin n) (v : PointWeight m) (g : Fin (t-1) ↪ Fin t),
      removed g = {j} ∧ Fits w v e g (fun _ => x) ∧
      ((m = n-1 ∧ (∑ i, v i) = ∑ i, w i) ∨
       (m = n ∧ (∑ i, v i) + 1 = ∑ i, w i)) := by
  obtain ⟨g,hg⟩ := keep_complement ({j} : Finset (Fin t)) (t := t-1) (by simp)
  by_cases hx : w x = 0
  · obtain ⟨e,he⟩ := keep_complement ({x} : Finset (Fin n)) (t := n-1) (by simp)
    let v : PointWeight (n-1) := fun i => w (e i)
    have hf : Fits w v e g (fun _ => x) := by
      intro i
      have hi : x ≠ e i := by
        intro hi
        have hmem : e i ∈ removed e := by rw [he,← hi]; simp
        exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rw [hg]
      simp [hi,v]
    refine ⟨n-1,e,v,g,hg,hf,Or.inl ⟨rfl,?_⟩⟩
    have heq : Finset.univ.map e = Finset.univ.erase x := by
      ext i
      have hi : i ∈ removed e ↔ i = x := by rw [he]; simp
      simp only [removed,Finset.mem_sdiff,Finset.mem_univ,true_and] at hi
      simp [Finset.mem_erase,← hi]
    change (∑ i, w (e i)) = ∑ i, w i
    have hl := Finset.sum_map Finset.univ e (fun i => w i)
    rw [heq] at hl
    have hs := Finset.sum_erase_add Finset.univ (fun i => w i) (Finset.mem_univ x)
    rw [hx,Nat.add_zero] at hs
    exact hl.symm.trans hs
  · let e := Function.Embedding.refl (Fin n)
    let v : PointWeight n := fun i => w i - (if x = i then 1 else 0)
    have he : ∀ i, v i + (if x = i then 1 else 0) = w i := by
      intro i
      unfold v
      by_cases h : x = i
      · subst i
        simp
        omega
      · simp [h]
    have hf : Fits w v e g (fun _ => x) := by
      intro i
      rw [hg,Finset.card_filter,Finset.sum_singleton]
      exact (he i).le
    refine ⟨n,e,v,g,hg,hf,Or.inr ⟨rfl,?_⟩⟩
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq] at hs
    simpa using hs

private theorem eraseColor (P : PaletteAssignment n t)
    (e : Fin m ↪ Fin n) (g : Fin (t-1) ↪ Fin t) (j : Fin t) (hg : removed g = {j})
    (A : Vertex m) :
    (P (liftVertex e A)).card ≤ (restrictPalette P e g A).card +
      (if j ∈ P (liftVertex e A) then 1 else 0) := by
  let B := liftVertex e A
  have sub : P B ⊆ (restrictPalette P e g A).map g ∪ ({j} : Finset (Fin t)).filter
      (fun i => i ∈ P B) := by
    intro i hi
    by_cases hm : i ∈ Finset.univ.map g
    · obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩, rfl⟩)
    · have hr : i ∈ removed g := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hm⟩
      rw [hg] at hr
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,hi⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_map, Finset.card_filter, Finset.sum_singleton] at h
  exact h

/-- The outstanding cost can be split arbitrarily between additional
credits `K` and direct charges `E`. Only off-center occurrences matter. -/
theorem peel {j : Fin t} {x : Fin n} (w : PointWeight n) (P : PaletteAssignment n t)
    (hp : Separated P) (K E : Vertex n → ℕ)
    (hpay : ∀ A ∈ colorClass P j, x ∉ A.val → 1 ≤ K A + E A) :
    ∃ (m : ℕ) (e : Fin m ↪ Fin n) (v : PointWeight m) (Q : PaletteAssignment m (t-1)),
      Separated Q ∧
      loss s v Q (fun A => C (liftVertex e A) + K (liftVertex e A)) ≤
        loss s w P C + ∑ A, E A ∧
      ((m = n-1 ∧ (∑ i, v i) = ∑ i, w i) ∨
       (m = n ∧ (∑ i, v i) + 1 = ∑ i, w i)) := by
  obtain ⟨m,e,v,g,hg,hf,hs⟩ := payCenter w j x
  refine ⟨m,e,v,restrictPalette P e g,hp.restrict e g,?_,hs⟩
  let f := fun A => weightedDemand s w A - ((P A).card + C A) + E A
  calc
    _ ≤ ∑ A, f (liftVertex e A) := by
      unfold loss
      refine Finset.sum_le_sum fun A _ => ?_
      have hd := hf.demand s A
      rw [hg,Finset.card_filter,Finset.sum_singleton] at hd
      have he := eraseColor P e g j hg A
      unfold f
      dsimp only
      by_cases hm : j ∈ P (liftVertex e A)
      · rw [ite_eq_left hm] at he
        by_cases hx : x ∈ (liftVertex e A).val
        · rw [ite_eq_left hx] at hd
          omega
        · have hh := hpay _ ((mem_colorClass_iff _ _ _).mpr hm) hx
          omega
      · rw [ite_eq_right hm] at he
        omega
    _ ≤ ∑ A, f A := by
      rw [← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by unfold f loss; rw [Finset.sum_add_distrib]

private theorem viaPeel {j : Fin t} {x : Fin n} {c' : ℕ} (w : PointWeight n)
    (P : PaletteAssignment n t) (hw : (∑ i, w i) = D) (hp : Separated P)
    (K E : Vertex n → ℕ) (hpay : ∀ A ∈ colorClass P j, x ∉ A.val → 1 ≤ K A + E A)
    (hc : Admissible (fun A => C A + K A) c') (he : (∑ A, E A) ≤ a)
    (hDel : Bound s (n-1) (t-1) D c' (L+a))
    (hDec : 0 < D → Bound s n (t-1) (D-1) c' (L+a)) :
    L ≤ loss s w P C := by
  obtain ⟨m,e,v,Q,hQ,hcost,hs⟩ := peel (s:=s) (C:=C) w P hp K E hpay
  have hbound : L+a ≤ loss s v Q (fun A => C (liftVertex e A) + K (liftVertex e A)) := by
    rcases hs with ⟨rfl,hv⟩ | ⟨rfl,hv⟩
    · exact hDel v Q _ (hv.trans hw) hQ (hc.restrict e)
    · exact hDec (by omega) v Q _ (by omega) hQ (hc.restrict e)
  omega

/-- A small exceptional family is charged one unit per exceptional member. -/
theorem small {j : Fin t} {x : Fin n} (w : PointWeight n) (P : PaletteAssignment n t)
    (hw : (∑ i, w i) = D) (hp : Separated P) (hc : Admissible C c)
    (hsmall : ((colorClass P j).filter fun A => x ∉ A.val).card ≤ a)
    (hDel : Bound s (n-1) (t-1) D c (L+a))
    (hDec : 0 < D → Bound s n (t-1) (D-1) c (L+a)) : L ≤ loss s w P C := by
  let F := (colorClass P j).filter fun A => x ∉ A.val
  let E := fun A => if A ∈ F then 1 else 0
  have hpay : ∀ A ∈ colorClass P j, x ∉ A.val → 1 ≤ 0 + E A := by
    intro A hA hx
    have ha : A ∈ F := Finset.mem_filter.mpr ⟨hA,hx⟩
    simp [E,ha]
  have he : (∑ A, E A) ≤ a := by
    change F.card ≤ a at hsmall
    simpa [E] using hsmall
  exact viaPeel w P hw hp (fun _ => 0) E hpay hc he hDel hDec

/-- A common four-point core absorbs every off-center occurrence
without adding to the direct charge. -/
theorem core {j : Fin t} {x : Fin n} (w : PointWeight n) (P : PaletteAssignment n t)
    (hw : (∑ i, w i) = D) (hp : Separated P) (hc : Admissible C c)
    (I : Finset (Fin n)) (hI : I.card = 4)
    (hcover : ∀ A ∈ colorClass P j, x ∉ A.val → I ⊆ A.val)
    (hDel : Bound s (n-1) (t-1) D (c+1) L)
    (hDec : 0 < D → Bound s n (t-1) (D-1) (c+1) L) : L ≤ loss s w P C := by
  let K := fun A : Vertex n => if I ⊆ A.val then 1 else 0
  have hpay : ∀ A ∈ colorClass P j, x ∉ A.val → 1 ≤ K A + 0 := by
    intro A hA hx
    simp [K,hcover A hA hx]
  exact viaPeel (a:=0) w P hw hp K (fun _ => 0) hpay (hc.add I hI) (by simp) hDel hDec

private theorem chooseRoute
    (hl : L + t*((n-1).choose 4) + c*(n-4) ≤ n.choose 5*s + (n-1).choose 4*D + t*z)
    (w : PointWeight n) (P : PaletteAssignment n t)
    (hw : (∑ i, w i) = D) (hc : Admissible C c)
    (h : ∀ j, L ≤ loss s w P C ∨ (colorClass P j).card + z ≤ (n-1).choose 4) :
    L ≤ loss s w P C := by
  by_contra hfail
  have ht := incidence (s:=s) (z:=z) w P hw hc (fun j => (h j).resolve_left hfail)
  omega

/-- Ordinary recurrence. It suffices to guarantee either a cheap color
removal or an incidence deficit for each intersecting family. -/
theorem stepPlain (_hn : 11 ≤ n)
    (hstep : ∀ F : ColorFamily n, IsIntersecting F →
      (∃ x : Fin n, (F.filter fun A => x ∉ A.val).card ≤ a) ∨ F.card + z ≤ (n-1).choose 4)
    (hl : L + t*((n-1).choose 4) + c*(n-4) ≤ n.choose 5*s + (n-1).choose 4*D + t*z)
    (hDel : Bound s (n-1) (t-1) D c (L+a))
    (hDec : 0 < D → Bound s n (t-1) (D-1) c (L+a)) : Bound s n t D c L := by
  intro w P C hw hp hc
  apply chooseRoute hl w P hw hc
  intro j
  rcases hstep _ (colorClass_isIntersecting P hp j) with ⟨x,hx⟩ | hcap
  · exact Or.inl (small w P hw hp hc hx hDel hDec)
  · exact Or.inr hcap

/-- Enhanced recurrence. The four-point alternative uses one additional
credit in place of a direct charge. The parameters `a,z` are the actual
thresholds used by the selected cut. -/
theorem step (_hn : 11 ≤ n)
    (hstep : ∀ F : ColorFamily n, IsIntersecting F →
      (∃ x : Fin n, (F.filter fun A => x ∉ A.val).card ≤ a) ∨
      (∃ x : Fin n, ∃ I : Finset (Fin n), I.card = 4 ∧ ∀ A ∈ F, x ∉ A.val → I ⊆ A.val) ∨
      F.card + z ≤ (n-1).choose 4)
    (hl : L + t*((n-1).choose 4) + c*(n-4) ≤ n.choose 5*s + (n-1).choose 4*D + t*z)
    (hDel : Bound s (n-1) (t-1) D c (L+a))
    (hDec : 0 < D → Bound s n (t-1) (D-1) c (L+a))
    (hCoreDel : Bound s (n-1) (t-1) D (c+1) L)
    (hCoreDec : 0 < D → Bound s n (t-1) (D-1) (c+1) L) : Bound s n t D c L := by
  intro w P C hw hp hc
  apply chooseRoute hl w P hw hc
  intro j
  rcases hstep _ (colorClass_isIntersecting P hp j) with ⟨x,hx⟩ | ⟨x,I,hI,hcov⟩ | hcap
  · exact Or.inl (small w P hw hp hc hx hDel hDec)
  · exact Or.inl (core w P hw hp hc I hI hcov hCoreDel hCoreDec)
  · exact Or.inr hcap

end K5.Credit


