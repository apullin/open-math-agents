import OMAStatements.S_mo_48474

-- Problem: mo-48474
-- Credit: @apullin

open Finset

theorem signed_counts {m : ℕ} (s : Fin m → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∑ i, s i) = ((univ.filter fun i => s i = 1).card : ℤ) -
      (univ.filter fun i => s i = -1).card ∧
    m = (univ.filter fun i => s i = 1).card + (univ.filter fun i => s i = -1).card := by
  constructor
  · rw [card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases hs i with h | h <;> norm_num [h]
  · rw [card_filter, card_filter, ← sum_add_distrib]
    calc
      m = ∑ _i : Fin m, (1 : ℕ) := by simp
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rcases hs i with h | h <;> norm_num [h]

theorem weight_bound {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i) :
    (m : ℤ) ≤ ∑ i, (w i : ℤ) := by
  calc
    (m : ℤ) = ∑ _i : Fin m, (1 : ℤ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => by exact_mod_cast hw i

theorem OMA.solution : type_of% @OMA.S_mo_48474.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m s hs
    obtain ⟨hsum, hcard⟩ := signed_counts s hs
    have hzero : (∑ i, s i) = 0 ↔
        (univ.filter fun i => s i = 1).card = (univ.filter fun i => s i = -1).card := by
      rw [hsum, sub_eq_zero, Nat.cast_inj]
    refine ⟨hzero, fun h => ⟨(univ.filter fun i => s i = 1).card, ?_⟩⟩
    rw [← hzero.mp h] at hcard
    exact hcard
  · simp [Fin.sum_univ_two, Fin.forall_fin_two]
  · intro m w hm hw
    have h := weight_bound w hw
    exact ⟨h, by omega⟩
  · rintro pair C hpair rfl ⟨H, hH⟩
    rw [hpair] at hH
    omega
