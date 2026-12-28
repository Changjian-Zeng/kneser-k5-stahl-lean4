import K5.TwelveCap
import K5.TwelveBudget
import K5.Omissions

namespace K5.Twelve

open Finset

variable {t D : ℕ} {w : PointWeight 12} {P : PaletteAssignment 12 t}

private theorem avoid (H : Finset (Fin t)) {u : ℕ} (ht : t - H.card = u) :
    ∃ g : Fin u ↪ Fin t, removed g = H := by
  have he : Hᶜ.card = u := by rw [card_compl,Fintype.card_fin,ht]
  let E := (equivFinOfCardEq he).symm
  let g : Fin u ↪ Fin t := ⟨fun i => (E i).val, fun _ _ h => E.injective (Subtype.ext h)⟩
  have hr : univ.map g = Hᶜ := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨k,_,rfl⟩ := mem_map.mp hj
      exact (E k).property
    · rw [card_map, card_univ,Fintype.card_fin,he]
  refine ⟨g,?_⟩
  ext j
  simp [removed,hr]

theorem full (hz : shortfall (weightedDemand 1 w) P = 0) :
    ∀ A, weightedDemand 1 w A ≤ (P A).card := by
  intro A
  exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero
    ((single_le_sum (f := fun B => weightedDemand 1 w B - (P B).card)
      (fun _ _ => Nat.zero_le _) (mem_univ A)).trans hz.le))

def mult (H : Finset (Fin t)) (z : Fin t → Fin 12) (x : Fin 12) :=
  (H.filter fun c => z c = x).card

theorem mult_total (H : Finset (Fin t)) (z : Fin t → Fin 12) :
    ∑ i, mult H z i = H.card := by
  unfold mult
  simpa using sum_card_fiberwise_eq_card_filter H univ z

def counts (P : PaletteAssignment 12 t) (e : Fin 11 ↪ Fin 12) (c : Fin t) :=
  (pull e (colorClass P c)).card

theorem total (hw : (∑ i,w i) = D) (hz : shortfall (weightedDemand 1 w) P = 0)
    (x : Fin 12) (e : Fin 11 ↪ Fin 12) (he : removed e = {x}) :
    462 + 210*D ≤ (∑ c, counts P e c) + 210*w x := by
  unfold PointWeight at w
  let v : PointWeight 11 := fun i => w (e i)
  let Q : PaletteAssignment 11 t := fun A => P (liftVertex e A)
  have hv : (∑ i,v i) + w x = D := by
    have hd : univ.map e = univ.erase x := by
      ext i
      have hi : i ∈ removed e ↔ i = x := by rw [he];simp
      simp only [removed,mem_sdiff,mem_univ,true_and] at hi
      simp [mem_erase,← hi]
    change (∑ i,w (e i)) + w x = D
    rw [← sum_map,hd,sum_erase_add _ _ (mem_univ _),hw]
  have hl : (∑ A, weightedDemand 1 v A) ≤ ∑ A,(Q A).card := by
    refine sum_le_sum fun A _ => ?_
    have h := full hz (liftVertex e A)
    change 1 + (A.val.map e).sum w ≤ _ at h
    rw [sum_map] at h
    exact h
  have hq : ∀ c, colorClass Q c = pull e (colorClass P c) := by
    intro c
    ext A
    rw [pull_mem,mem_colorClass_iff,mem_colorClass_iff]
  rw [weightedDemand_sum_closed,← total_colorClass_card_eq_total_palette_card Q] at hl
  simp_rw [hq] at hl
  rw [show Nat.choose 11 5 = 462 by decide,show Nat.choose (11-1) 4 = 210 by decide] at hl
  unfold counts
  omega

private theorem counts_le (hp : Separated P) (e : Fin 11 ↪ Fin 12) (c : Fin t) :
    counts P e c ≤ 210 := by
  let Q : PaletteAssignment 11 t := fun A => P (liftVertex e A)
  have hq : Separated Q := fun _ _ h => hp ((disjoint_map _).mpr h)
  have heq : pull e (colorClass P c) = colorClass Q c := by
    ext A
    rw [pull_mem,mem_colorClass_iff,mem_colorClass_iff]
  unfold counts
  rw [heq]
  exact (colorClass_card_le_erdos_ko_rado Q hq c (by decide)).trans (by decide)

private theorem counts_charge (hp : Separated P) (x : Fin 12)
    (e : Fin 11 ↪ Fin 12) (he : removed e = {x}) (z : Fin t → Fin 12) (c : Fin t) :
    counts P e c ≤ exceptions P z c + (if z c = x then 0 else 210) := by
  split
  · rename_i hx
    have hsub : (pull e (colorClass P c)).map (liftVertex e) ⊆
        (colorClass P c).filter (fun A => z c ∉ A.val) := by
      intro A ha
      obtain ⟨B,hb,rfl⟩ := mem_map.mp ha
      refine mem_filter.mpr ⟨pull_mem.mp hb,?_⟩
      intro h
      have hn : z c ∈ removed e := by simp [he,hx]
      exact (mem_sdiff.mp hn).2 (map_subset_map.mpr (subset_univ B.val) h)
    have h := card_le_card hsub
    rw [card_map] at h
    exact h.trans (Nat.le_add_right _ _)
  · exact (counts_le hp e c).trans (Nat.le_add_left _ _)

/-- Charge the colors of an arbitrary prefix at the point where they
use more stars than its weight. No signed point weights are needed. -/
theorem prefix_bound (hw : (∑ i,w i) = D) (hp : Separated P)
    (hz : shortfall (weightedDemand 1 w) P = 0) (H : Finset (Fin t))
    (z : Fin t → Fin 12) (x : Fin 12) (hx : w x < mult H z x)
    {L : ℕ} (hl : ∀ (e : Fin 11 ↪ Fin 12) (c : Fin t), c ∉ H → counts P e c ≤ L) :
    672 + 210*D ≤ (∑ c ∈ H, exceptions P z c) + H.card*210 + (t-H.card)*L := by
  obtain ⟨e,he⟩ := avoid ({x} : Finset (Fin 12)) (show 12 - ({x} : Finset (Fin 12)).card = 11 by simp)
  have ht := total hw hz x e he
  have h1 : (∑ c ∈ H, counts P e c) + (mult H z x)*210 ≤
      (∑ c ∈ H, exceptions P z c) + H.card*210 := by
    unfold mult
    rw [card_filter,sum_mul,← sum_add_distrib]
    conv_rhs => rw [← Nat.nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have h := counts_charge hp x e he z c
    split_ifs at * <;> omega
  have h2 : (∑ c ∈ Hᶜ, counts P e c) ≤ (t-H.card)*L := by
    have hh := sum_le_sum (s := Hᶜ) (g := fun _ => L) (f := counts P e)
      fun c hc => hl e c (mem_compl.mp hc)
    rwa [sum_const,Nat.nsmul_eq_mul,card_compl,Fintype.card_fin] at hh
  have h3 := sum_add_sum_compl H (counts P e)
  omega

theorem first (ht : t = D+3) (hw : (∑ i,w i) = D) (hp : Separated P)
    (hz : shortfall (weightedDemand 1 w) P = 0) (z : Fin t → Fin 12)
    (H : Finset (Fin t)) (hh : H.card = D) : 22 ≤ ∑ c ∈ H, exceptions P z c := by
  by_cases h : ∀ x, mult H z x ≤ w x
  · obtain ⟨g,hg⟩ := avoid H (show t-H.card = 3 by omega)
    let e := Function.Embedding.refl (Fin 12)
    have hf : Fits w (fun _ => 0) e g z := by
      intro i
      rw [hg,Nat.zero_add]
      exact h i
    have hl := (three_miss _ (hp.restrict e g)).trans (restrict_shortfall 1 P hf)
    rwa [hz,Nat.zero_add,hg] at hl
  push Not at h
  obtain ⟨x,hx⟩ := h
  have hl := prefix_bound hw hp hz H z x hx (L := 210) (fun e c _ => counts_le hp e c)
  omega

theorem second (cap : Cap11) (ht : t = D+3) (hw : (∑ i,w i) = D) (hp : Separated P)
    (hz : shortfall (weightedDemand 1 w) P = 0) (z : Fin t → Fin 12)
    (hmin : ∀ c i, exceptions P z c ≤ ((colorClass P c).filter fun A => i ∉ A.val).card)
    (H : Finset (Fin t)) (hh : H.card = D+1) :
    42 ≤ ∑ c ∈ H, exceptions P z c ∧
      ((∀ c ∉ H, 3 ≤ exceptions P z c) → 60 ≤ ∑ c ∈ H, exceptions P z c) := by
  obtain ⟨x,hx⟩ : ∃ x, w x < mult H z x := by
    by_contra! h
    have hb := sum_le_sum (s := univ) (f := mult H z) (g := w) fun x _ => h x
    rw [mult_total,hw] at hb
    omega
  constructor
  · have hl := prefix_bound hw hp hz H z x hx (L := 210) (fun e c _ => counts_le hp e c)
    omega
  intro h
  have hl := prefix_bound hw hp hz H z x hx (L := 201) (fun e c hc =>
    restriction_cap cap e (colorClass P c) (colorClass_isIntersecting P hp c)
      (fun i => (h c hc).trans (hmin c i)))
  omega

theorem large_uncentered (cap : Cap11) (cap' : Cap12) (ht : t = D+3) (hd : 4 ≤ D)
    (hw : (∑ i,w i) = D) (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (hu : ∀ c x, 1 ≤ ((colorClass P c).filter fun A => x ∉ A.val).card) : False := by
  have hm (c : Fin t) : ∃ x, ∀ i, ((colorClass P c).filter fun A => x ∉ A.val).card ≤
      ((colorClass P c).filter fun A => i ∉ A.val).card := by
    obtain ⟨x,_,hx⟩ := exists_min_image (univ : Finset (Fin 12))
      (fun i : Fin 12 => ((colorClass P c).filter fun A : Vertex 12 => i ∉ A.val).card) univ_nonempty
    exact ⟨x,fun i => hx i (mem_univ _)⟩
  choose z hmin using hm
  refine budget ht hd (exceptions P z) ?_ (first ht hw hp hz z) (second cap ht hw hp hz z hmin)
  have hcost (c : Fin t) : (colorClass P c).card + price (exceptions P z c) ≤ 316 := by
    have hl := cap' _ (colorClass_isIntersecting P hp c) (exceptions P z c) (hmin c)
    have h1 : 1 ≤ exceptions P z c := hu c (z c)
    unfold price
    split_ifs at * <;> omega
  have hs := sum_le_sum (s := univ) (f := fun c => (colorClass P c).card + price (exceptions P z c))
    (g := fun _ => 316) (fun c _ => hcost c)
  rw [sum_add_distrib,total_colorClass_card_eq_total_palette_card,sum_const,
    card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hs
  have hl := sum_le_sum (s := univ) (f := weightedDemand 1 w) (g := fun A => (P A).card)
    (fun A _ => full hz A)
  rw [weightedDemand_sum_closed,hw,show Nat.choose 12 5 = 792 by decide,
    show Nat.choose (12-1) 4 = 330 by decide] at hl
  omega

end K5.Twelve
