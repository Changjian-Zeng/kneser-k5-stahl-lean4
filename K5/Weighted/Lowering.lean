import K5.Weighted.Restriction

namespace K5.Stahl
variable {n t : ℕ}

theorem neighbor (hn : 10 ≤ n) (A : Vertex n) : ∃ B, KneserAdj A B := by
  have hc : 5 ≤ A.valᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin,A.property]
    omega
  obtain ⟨T,hs,ht⟩ := Finset.exists_subset_card_eq hc
  exact ⟨⟨T,ht⟩,Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_compl.mp (hs hj)) hi⟩

/-- A certificate for removing two global colors. Any newly inserted color
is the first missing one. When neither color was present the first is erased. -/
def Trim (S F T : Finset (Fin t)) : Prop :=
  T ⊆ Sᶜ ∧ T.card + 1 = F.card ∧
  (∀ i ∈ T, i ∈ F ∨ (S ⊆ F ∧ ∀ j ∉ F, i ≤ j)) ∧
  (Disjoint F S → ∀ i ∈ T, ∃ j ∈ F, j < i)

theorem trim_exists (S F : Finset (Fin t)) (hs : S.card = 2)
    (hf : F.Nonempty) (hc : Fᶜ.Nonempty) : ∃ T, Trim S F T := by
  have hdiff : F \ S ⊆ Sᶜ := fun i h => Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2
  have hcard := Finset.card_sdiff_add_card_inter F S
  by_cases h : Disjoint F S
  · refine ⟨F.erase (F.min' hf),?_,?_,?_,?_⟩
    · intro i hi
      exact Finset.mem_compl.mpr (Finset.disjoint_left.mp h (Finset.mem_erase.mp hi).2)
    · rw [Finset.card_erase_of_mem (F.min'_mem hf)]
      have := Finset.card_pos.mpr hf
      omega
    · exact fun i hi => Or.inl (Finset.mem_erase.mp hi).2
    · intro _ i hi
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
      exact ⟨_,F.min'_mem hf,lt_of_le_of_ne (F.min'_le i hm) (Ne.symm hne)⟩
  by_cases sub : S ⊆ F
  · let x := Fᶜ.min' hc
    have hx : x ∉ F := Finset.mem_compl.mp (Fᶜ.min'_mem hc)
    refine ⟨insert x (F \ S),Finset.insert_subset (Finset.mem_compl.mpr (fun hi => hx (sub hi))) hdiff,?_,?_,fun hd => (h hd).elim⟩
    · rw [Finset.card_insert_of_notMem (fun hi => hx (Finset.mem_sdiff.mp hi).1)]
      rw [Finset.inter_eq_right.mpr sub] at hcard
      omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | he
      · exact Or.inr ⟨sub,fun j hj => Fᶜ.min'_le j (Finset.mem_compl.mpr hj)⟩
      · exact Or.inl (Finset.mem_sdiff.mp he).1
  · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (mt Finset.disjoint_iff_inter_eq_empty.mpr h))
    have hlt : (F ∩ S).card < S.card := by
      by_contra! hle
      have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hle
      exact sub (he ▸ (show F ∩ S ⊆ F from Finset.inter_subset_left))
    exact ⟨F \ S,hdiff,by omega,fun _ hi => Or.inl (Finset.mem_sdiff.mp hi).1,
      fun hd => (h hd).elim⟩

theorem trim_new {S F G U : Finset (Fin t)} {i : Fin t}
    (h : Disjoint F G) (hu : Trim S G U)
    (hi : S ⊆ F ∧ ∀ j ∉ F, i ≤ j) : i ∉ U := by
  intro hu'
  have hd : Disjoint G S := h.symm.mono_right hi.1
  obtain ⟨j,hj,hlt⟩ := hu.2.2.2 hd i hu'
  exact (not_lt_of_ge (hi.2 j (Finset.disjoint_left.mp h.symm hj))) hlt

theorem trim_disjoint {S F G T U : Finset (Fin t)} (h : Disjoint F G)
    (ht : Trim S F T) (hu : Trim S G U) : Disjoint T U := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rcases ht.2.2.1 i hi with hf | hf
  · rcases hu.2.2.1 i hj with hg | hg
    · exact Finset.disjoint_left.mp h hf hg
    · exact trim_new h.symm ht hg hi
  · exact trim_new h hu hf hj

theorem lower_one (hn : 10 ≤ n) (D : Vertex n → ℕ) (P : PaletteAssignment n t)
    (hp : IsWeightedColoring (fun A => D A + 1) P) :
    2 ≤ t ∧ ∃ Q : PaletteAssignment n (t-2), IsWeightedColoring D Q := by
  have pos (A : Vertex n) : (P A).Nonempty := Finset.card_pos.mp (by rw [hp.1]; exact Nat.succ_pos _)
  have neg (A : Vertex n) : (P A)ᶜ.Nonempty := by
    obtain ⟨B,hb⟩ := neighbor hn A
    obtain ⟨i,hi⟩ := pos B
    exact ⟨i,Finset.mem_compl.mpr (Finset.disjoint_left.mp (hp.2 hb).symm hi)⟩
  have ht : 2 ≤ t := by
    obtain ⟨A,_,ha⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (show 5 ≤ _ by simp; omega)
    let V : Vertex n := ⟨A,ha⟩
    have h1 := Finset.card_pos.mpr (pos V)
    have h2 := Finset.card_pos.mpr (neg V)
    rw [Finset.card_compl,Fintype.card_fin] at h2
    omega
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
    (show 2 ≤ (Finset.univ : Finset (Fin t)).card by simpa)
  obtain ⟨T,hh⟩ := Classical.axiomOfChoice (fun A => trim_exists S (P A) hs (pos A) (neg A))
  let e := Finset.equivFinOfCardEq (s := Sᶜ) (n := t-2) (by rw [Finset.card_compl,Fintype.card_fin,hs])
  refine ⟨ht,fun A => ((T A).subtype (· ∈ Sᶜ)).map e.toEmbedding,?_,?_⟩
  · intro A
    rw [Finset.card_map, Finset.card_subtype,Finset.filter_true_of_mem (fun i hi => (hh A).1 hi)]
    exact Nat.add_right_cancel ((hh A).2.1.trans (hp.1 A))
  · intro A B hab
    apply (Finset.disjoint_map _).mpr
    exact Finset.disjoint_left.mpr fun i hi hj =>
      Finset.disjoint_left.mp (trim_disjoint (hp.2 hab) (hh A) (hh B))
        (Finset.mem_subtype.mp hi) (Finset.mem_subtype.mp hj)

end K5.Stahl
