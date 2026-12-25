import OMAStatements.S_mo_511224

-- Problem: mo-511224
-- Credit: @apullin

namespace Catalan511224

def chi (n : ℕ) : ℤ := if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

lemma chi_period (n : ℕ) : chi (n + 4) = chi n := by
  unfold chi
  split_ifs <;> omega

lemma chi_odd (k : ℕ) : chi (2 * k + 1) = (-1 : ℤ) ^ k := by
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  unfold chi
  split_ifs <;> omega

lemma chi_mod (a : ℕ) : chi a = chi (a % 4) := by
  simp [chi, Nat.mod_mod_of_dvd a (show 2 ∣ 4 by decide)]

lemma chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by
  rw [chi_mod (a * b), Nat.mul_mod, ← chi_mod, chi_mod a, chi_mod b]
  have h : ∀ i j : Fin 4, chi (i.val * j.val) = chi i.val * chi j.val := by decide
  exact h ⟨_, Nat.mod_lt a (by decide)⟩ ⟨_, Nat.mod_lt b (by decide)⟩

noncomputable def term (k : ℕ) : ℝ := (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2

lemma term_summable : Summable term := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
    (i := fun k : ℕ => 2 * k + 1) (by intro a b h; dsimp at h; omega)
  apply hs.of_norm_bounded
  intro k
  simp [term, Function.comp_def, norm_div, norm_pow, Real.norm_of_nonneg
    (show (0 : ℝ) ≤ 2 * (k : ℝ) + 1 by positivity)]

lemma dirichlet_sum : (∑' k, term k) = ∑' n : ℕ, (chi n : ℝ) / (n : ℝ) ^ 2 := by
  let f (n : ℕ) : ℝ := (chi n : ℝ) / (n : ℝ) ^ 2
  have he : HasSum (fun k => f (2 * k)) 0 := by
    simp [f, chi]
  have ho : HasSum (fun k => f (2 * k + 1)) (∑' k, term k) := by
    have h : (fun k => f (2 * k + 1)) = term := by
      funext k
      simp [f, chi_odd, term]
    rw [h]
    exact term_summable.hasSum
  simpa using (HasSum.even_add_odd (f := f) he ho).tsum_eq.symm

lemma positive_pairs {f : ℕ → ℝ} (hf : Summable f)
    (hp : ∀ k, 0 < f (2 * k) + f (2 * k + 1)) : 0 < ∑' n, f n := by
  have he : Summable (fun k => f (2 * k)) :=
    hf.comp_injective (i := fun k => 2 * k) (by intro a b h; dsimp at h; omega)
  have ho : Summable (fun k => f (2 * k + 1)) :=
    hf.comp_injective (i := fun k => 2 * k + 1) (by intro a b h; dsimp at h; omega)
  rw [(HasSum.even_add_odd (f := f) he.hasSum ho.hasSum).tsum_eq, ← he.tsum_add ho]
  exact (he.add ho).tsum_pos (fun i => (hp i).le) 0 (hp 0)

lemma signed_tail (m : ℕ) : 0 < (-1 : ℝ) ^ m * ∑' k, term (k + m) := by
  rw [← tsum_mul_left]
  apply positive_pairs (((summable_nat_add_iff m).mpr term_summable).mul_left _)
  intro k
  rw [show 2 * k + 1 + m = (2 * k + m) + 1 by omega]
  have h (n : ℕ) : 0 < 1 / (2 * (n : ℝ) + 1) ^ 2 -
      1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
    apply sub_pos.mpr
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    gcongr
    linarith
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    simp
  unfold term
  rw [pow_succ (-1 : ℝ) (2 * k + m), pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
    ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, hsq, one_mul, neg_div, ← sub_eq_add_neg]
  exact h (2 * k + m)

lemma bounds : (8 / 9 : ℝ) < ∑' k, term k ∧ (∑' k, term k) < (209 / 225 : ℝ) := by
  constructor
  · rw [← term_summable.sum_add_tsum_nat_add 2]
    have h : (∑ k ∈ Finset.range 2, term k) = 8 / 9 := by
      norm_num [Finset.sum_range_succ, term]
    rw [h]
    simpa using signed_tail 2
  · rw [← term_summable.sum_add_tsum_nat_add 3]
    have h : (∑ k ∈ Finset.range 3, term k) = 209 / 225 := by
      norm_num [Finset.sum_range_succ, term]
    rw [h]
    simpa [show (-1 : ℝ) ^ 3 = -1 by norm_num] using signed_tail 3

end Catalan511224

open Catalan511224

theorem OMA.solution : type_of% @OMA.S_mo_511224.main := by
  exact ⟨⟨by decide, chi_period, chi_mul, chi_odd⟩, term_summable, dirichlet_sum, bounds⟩
