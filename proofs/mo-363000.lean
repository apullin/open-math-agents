import OMAStatements.S_mo_363000

-- Problem: mo-363000
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace BallMass

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

lemma refine_inv (n : ℕ) :
    ((p : ℚ_[q]) ^ n)⁻¹ = (p : ℚ_[q]) * ((p : ℚ_[q]) ^ (n + 1))⁻¹ := by
  have h : (p : ℚ_[q]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

lemma unique_mass (μ : ℕ → ℕ → ℚ_[q]) (h0 : μ 0 0 = 1)
    (hs : ∀ n a, a < p ^ n → μ n a = ∑ j ∈ Finset.range p, μ (n + 1) (a + j * p ^ n))
    (ht : ∀ n a, a < p ^ n → μ n a = μ n 0) :
    ∀ n a, a < p ^ n → μ n a = ((p : ℚ_[q]) ^ n)⁻¹ := by
  intro n a ha
  rw [ht n a ha]
  clear ha a
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    apply mul_left_cancel₀ (show (p : ℚ_[q]) ≠ 0 by exact_mod_cast hp.out.ne_zero)
    rw [← refine_inv, ← ih, hs n 0 (pow_pos hp.out.pos _)]
    symm
    calc
      _ = ∑ _j ∈ Finset.range p, μ (n + 1) 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        apply ht
        rw [zero_add, pow_succ', Nat.mul_lt_mul_right (pow_pos hp.out.pos _)]
        exact Finset.mem_range.mp hj
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma unit_norm (h : p ≠ q) (n : ℕ) :
    ‖((p : ℚ_[q]) ^ n)⁻¹‖ = 1 := by
  have h1 : ‖(p : ℚ_[q])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hq.out hp.out).mpr h.symm)
  rw [norm_inv, norm_pow, h1, one_pow, inv_one]

lemma large_norm (p : ℕ) [hp : Fact p.Prime] (C : ℝ) :
    ∃ n : ℕ, C < ‖((p : ℚ_[p]) ^ n)⁻¹‖ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (show 1 < (p : ℝ) by exact_mod_cast hp.out.one_lt)
  exact ⟨n, by rwa [norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]⟩

end BallMass

theorem OMA.solution : type_of% @OMA.S_mo_363000.main := by
  intro p q hp hq
  refine ⟨BallMass.unique_mass, ?_⟩
  constructor
  · rintro ⟨μ, h0, hs, ht, C, hC⟩ rfl
    obtain ⟨n, hn⟩ := BallMass.large_norm p C
    have hpos : 0 < p ^ n := pow_pos hp.out.pos _
    rw [← BallMass.unique_mass μ h0 hs ht n 0 hpos] at hn
    exact hn.not_ge (hC n 0 hpos)
  · intro h
    refine ⟨fun n _ => ((p : ℚ_[q]) ^ n)⁻¹, by simp, ?_, fun _ _ _ => rfl, 1, ?_⟩
    · intro n a ha
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact BallMass.refine_inv n
    · intro n a ha
      exact (BallMass.unit_norm h n).le
