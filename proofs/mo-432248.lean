import OMAStatements.S_mo_432248

-- Problem: mo-432248
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432248.main) := by ...). No sorry, no axiom, no native_decide.

-- Proof idea (standard Bony remainder summability step): with r = 2^(-(s+t)) < 1,
-- the submultiplicative norm gives ‖a p * b p‖ ≤ ‖a p‖ ‖b p‖ ≤ A B r^p
-- (note A ≥ 0 follows from the p = 0 bound), so the series is dominated by the
-- geometric series A B ∑ r^p = A B / (1 - r).

theorem OMA.solution : type_of% @OMA.S_mo_432248.main := by
  intro E _ _ a b s t A B hst ha hb
  set r : ℝ := (2 : ℝ) ^ (-(s + t)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have key : ∀ p : ℕ, ‖a p * b p‖ ≤ A * B * r ^ p := by
    intro p
    have h1 := ha p
    have h2 := hb p
    have hA : 0 ≤ A * (2 : ℝ) ^ (-(s * (p : ℝ))) := le_trans (norm_nonneg _) h1
    calc ‖a p * b p‖ ≤ ‖a p‖ * ‖b p‖ := norm_mul_le _ _
      _ ≤ (A * (2 : ℝ) ^ (-(s * (p : ℝ)))) * (B * (2 : ℝ) ^ (-(t * (p : ℝ)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) hA
      _ = A * B * ((2 : ℝ) ^ (-(s * (p : ℝ))) * (2 : ℝ) ^ (-(t * (p : ℝ)))) := by ring
      _ = A * B * r ^ p := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hr, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 2
          ring
  have hs : HasSum (fun p : ℕ => A * B * r ^ p) (A * B * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left (A * B)
  refine ⟨Summable.of_norm_bounded hs.summable key, ?_⟩
  rw [div_eq_mul_inv]
  exact tsum_of_norm_bounded hs key
