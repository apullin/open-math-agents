import OMAStatements.S_mo_378665

-- Problem: mo-378665
-- Credit: @apullin
-- Sign obstruction from the upstream statement comment on the update to
-- https://mathoverflow.net/questions/378665

open OMA.S_mo_378665

private lemma le_li2 {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : x ≤ li2 x := by
  have hp : Summable (fun r : ℕ => 1 / ((r : ℝ) + 1) ^ 2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hs : Summable (fun r : ℕ => x ^ (r + 1) / ((r : ℝ) + 1) ^ 2) :=
    .of_nonneg_of_le (fun _ => by positivity)
      (fun _ => div_le_div_of_nonneg_right (pow_le_one₀ hx hx') (by positivity)) hp
  simpa [li2] using hs.le_tsum 0 (fun _ _ => by positivity)

private lemma harmonic_le_li2_sum (n : ℕ) :
    (harmonic n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, li2 (1 / (k : ℝ)) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  refine Finset.sum_le_sum fun k hk => le_li2 (by positivity) ?_
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (Finset.mem_Icc.mp hk).1)

private lemma zeta_sum_nonneg :
    0 ≤ ∑' r : ℕ, (riemannZeta (r + 2 : ℂ)).re / ((r + 2 : ℝ) ^ 2) := by
  refine tsum_nonneg fun r => div_nonneg ?_ (by positivity)
  have hr : 1 < (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  simpa using (riemannZeta_re_pos_of_one_lt hr).le

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378665.main) := by
  intro h
  have hu := le_of_tendsto h (b := -Real.eulerMascheroniConstant)
    (Filter.Eventually.of_forall fun n => by linarith [harmonic_le_li2_sum n])
  linarith [zeta_sum_nonneg, Real.one_half_lt_eulerMascheroniConstant]
