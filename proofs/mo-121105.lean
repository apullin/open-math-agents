import OMAStatements.S_mo_121105

-- Problem: mo-121105
-- Credit: @apullin

private theorem degree_bound {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, 2 ≤ d i) :
    2 ^ k ≤ ∏ i, d i := by
  simpa using Finset.prod_le_prod' (s := Finset.univ) (fun i _ => hd i)

private theorem degree_not_prime {k : ℕ} (d : Fin k → ℕ) (hk : 2 ≤ k)
    (hd : ∀ i, 2 ≤ d i) : ¬ Nat.Prime (∏ i, d i) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Fin.prod_univ_succ]
    have htail : 1 < ∏ i : Fin k, d i.succ :=
      lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : k ≠ 0))
        (degree_bound (fun i : Fin k => d i.succ) (fun i => hd i.succ))
    exact Nat.not_prime_mul (by have := hd 0; omega) htail.ne'

private theorem degree_sum_bound {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, 2 ≤ d i) :
    2 * k ≤ ∑ i, d i := by
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)

private theorem curve_sum_bound {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : 3 ≤ x * y) : 4 ≤ x + y := by
  by_cases h₁ : x = 1
  · rw [h₁, one_mul] at h
    omega
  by_cases h₂ : y = 1
  · rw [h₂, mul_one] at h
    omega
  omega

theorem OMA.solution : type_of% @OMA.S_mo_121105.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k d hd
    have h := degree_bound d hd
    exact ⟨h, Nat.le_log_of_pow_le (by decide) h⟩
  · rintro k D hk hp ⟨d, hd, rfl⟩
    exact degree_not_prime d hk hd hp
  · rintro ⟨d, hd, he⟩
    have := degree_bound d hd
    omega
  · rintro ⟨d, hd, he⟩
    have := degree_bound d hd
    omega
  · intro d hd he
    rw [Fin.prod_univ_two] at he
    have h₀ := hd 0
    have h₁ := hd 1
    constructor <;> nlinarith
  · intro k n d hd
    have h := degree_sum_bound d hd
    unfold OMA.S_mo_121105.canonShift
    rw [← Nat.cast_sum]
    omega
  · intro k n hk
    omega
  · intro d hd
    omega
  · intro x y hx hy h
    have hs := curve_sum_bound hx hy h
    have hn : 0 ≤ (x * y : ℤ) * ((x : ℤ) + (y : ℤ) - 4) :=
      mul_nonneg (by positivity) (by omega)
    exact ⟨hn, by omega⟩
