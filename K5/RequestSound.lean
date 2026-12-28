import K5.RequestBase

namespace K5.Request

variable {f : ℕ → Fin 4} {s i j k : ℕ}

def Holds (f : ℕ → Fin 4) (s : ℕ) : Prop :=
  ∀ x y : ℕ, x < 32 → y < 32 →
    (s.testBit (slot x y) = true → f x = f y) ∧
    (s.testBit (slot x y + 1) = true → f x ≠ f y)

def NoRainbow (f : ℕ → Fin 4) : Prop :=
  ∀ x y z r : ℕ, x < 32 → y < 32 → z < 32 →
    avoids x r = true → avoids y r = true → avoids z r = true →
    f x ≠ f z → f y ≠ f z → f x = f y

private theorem slot_unique {x y : ℕ} (hi : i < 32) (hj : j < 32)
    (hx : x < 32) (hy : y < 32) (h : slot i j = slot x y) :
    i = x ∧ j = y ∨ i = y ∧ j = x := by
  simp only [slot,max_def,min_def] at h
  split_ifs at h <;> omega

private theorem slot_even {x y : ℕ} : slot i j ≠ slot x y + 1 := by
  unfold slot
  omega

private theorem put_eq (hs : Holds f s) (hi : i < 32) (hj : j < 32)
    (he : f i = f j) : Holds f (put s (slot i j)) := by
  intro x y hx hy
  simp only [put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  obtain ⟨u,v⟩ := hs x y hx hy
  constructor
  · rintro (h|h)
    · exact u h
    · rcases slot_unique hi hj hx hy h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact he
      · exact he.symm
  · rintro (h|h)
    · exact v h
    · exact (slot_even h).elim

private theorem put_ne (hs : Holds f s) (hi : i < 32) (hj : j < 32)
    (he : f i ≠ f j) : Holds f (put s (slot i j + 1)) := by
  intro x y hx hy
  simp only [put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  obtain ⟨u,v⟩ := hs x y hx hy
  constructor
  · rintro (h|h)
    · exact u h
    · exact (slot_even h.symm).elim
  · rintro (h|h)
    · exact v h
    · rcases slot_unique hi hj hx hy (Nat.add_right_cancel h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact he
      · exact he.symm

private theorem infer_sound (hf : NoRainbow f) (hs : Holds f s)
    (hi : i < 32) (hj : j < 32) (hk : k < 32) (r : ℕ) :
    Holds f (inferStep s i j k r) := by
  obtain ⟨u,v⟩ := hs i k hi hk
  obtain ⟨a,b⟩ := hs j k hj hk
  unfold inferStep
  split
  · split
    · next h =>
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      exact put_eq hs hi hj ((u h₁).trans (a h₂).symm)
    · exact hs
  split
  · split
    · next h =>
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      exact put_ne hs hi hj fun he => b h₂ (he.symm.trans (u h₁))
    · exact hs
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h₁,h₂⟩,a⟩,b⟩,c⟩ := h
    exact put_eq hs hi hj (hf i j k (r-2) hi hj hk a b c (v h₁) ((hs j k hj hk).2 h₂))
  · exact hs

private theorem chain_sound (hf : NoRainbow f) (hs : Holds f s) (L : List ℕ) :
    Holds f (L.foldl step s) := by
  induction L generalizing s with
  | nil => exact hs
  | cons t ts ih =>
    exact ih (infer_sound (i:=t%32) (j:=t/32%32) (k:=t/1024%32)
      hf hs (by omega) (by omega) (by omega) (t/32768))

/-- Every accepted tree excludes every assignment satisfying the initial
facts and all the triangle constraints. -/
theorem check_sound (hf : NoRainbow f) (hs : Holds f s) (T : Tree) (h : check s T = true) :
    False := by
  induction T generalizing s with
  | leaf e =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u,v⟩ := hs (e/32%32) (e%32) (by omega) (by omega)
    exact v h₂ (u h₁)
  | chain L T ih => exact ih (chain_sound hf hs L) h
  | fork e y n ihy ihn =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : f (e/32%32) = f (e%32)
    · exact ihy (put_eq hs (by omega) (by omega) he) h₁
    · exact ihn (put_ne hs (by omega) (by omega) he) h₂

end K5.Request
