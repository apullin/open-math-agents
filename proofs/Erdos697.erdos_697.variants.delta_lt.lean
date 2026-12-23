import FormalConjectures.ErdosProblems.«697»

-- Problem: Erdos697.erdos_697.variants.delta_lt (known)
-- Credit: @apullin

open Filter Real Finset
open scoped Topology

namespace Density697

theorem periodic_density (p : ℕ → Prop) [DecidablePred p] {P : ℕ}
    (hP : 0 < P) (hp : Function.Periodic p P) :
    Set.HasDensity {n | p n} ((Nat.count p P : ℝ) / P) := by
  let D : ℝ := (Nat.count p P : ℝ) / P
  -- The discrepancy repeats every P steps, so dividing it by n gives a null sequence.
  let E (n : ℕ) : ℝ := Nat.count p n - n * D
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have per : Function.Periodic E P := by
    intro n
    have shift : (fun k => p (k + P)) = p := funext hp
    dsimp [E]
    rw [Nat.count_add']
    have hs : Nat.count (fun k => p (k + P)) n = Nat.count p n := by
      simp only [shift]
    rw [hs, Nat.cast_add, Nat.cast_add, add_mul,
        show (P : ℝ) * D = Nat.count p P from mul_div_cancel₀ _ hPr.ne']
    ring
  obtain ⟨C, hC⟩ := ((Set.finite_Iio P).image (fun k => ‖E k‖)).bddAbove
  have count (n : ℕ) : ({i | p i} ∩ Set.Iio n).ncard = Nat.count p n := by
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [and_comm]
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Nat.ncard_Iio, count]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ‖E n‖ ≤ C := by
    rw [← per.map_mod_nat n]
    exact hC ⟨n % P, Nat.mod_lt n hP, rfl⟩
  change ‖(Nat.count p n : ℝ) / n - D‖ ≤ C / n
  rw [show (Nat.count p n : ℝ) / n - D = E n / n by dsimp [E]; field_simp,
    norm_div, Real.norm_of_nonneg hn'.le]
  exact div_le_div_of_nonneg_right h hn'.le

theorem multiples_bound {P d : ℕ} (hd : d ∣ P) :
    ((range P).filter fun n => d ∣ n).card ≤ P / d := by
  let f := fun i => d * i
  have h : ((range P).filter fun n => d ∣ n) ⊆ (range (P / d)).image f := by
    intro n hn
    obtain ⟨hlt, k, rfl⟩ := mem_filter.mp hn
    apply mem_image.mpr
    refine ⟨k, mem_range.mpr ?_, rfl⟩
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [Nat.mul_div_cancel' hd]
    exact mem_range.mp hlt
  exact (card_le_card h).trans (card_image_le.trans (card_range _).le)

-- The enlarged index set contains 1 even when no divisor is eligible.
-- This ensures strictness in the comparison with the harmonic sum.
theorem reciprocal_bound {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    (∑ k ∈ Icc 1 ⌊exp x⌋₊, (1 : ℝ) / (m * k + 1 : ℕ)) < (x + 1) / m := by
  have he : 1 ≤ exp x := Real.one_le_exp_iff.mpr hx
  have hn : (Icc 1 ⌊exp x⌋₊).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr he⟩⟩
  calc
    _ < ∑ k ∈ Icc 1 ⌊exp x⌋₊, (k : ℝ)⁻¹ / m := by
      apply sum_lt_sum_of_nonempty hn
      intro k hk
      have hk' : 0 < k := (mem_Icc.mp hk).1
      push_cast
      rw [← one_div, div_div, mul_comm (k : ℝ)]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    _ = (harmonic ⌊exp x⌋₊ : ℝ) / m := by
      rw [← Finset.sum_div, harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa [Real.log_exp, add_comm] using harmonic_floor_le_one_add_log (exp x) he

def Eligible (m : ℕ) (x : ℝ) (n : ℕ) : Prop :=
  ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp x) ∧ d ∣ n

theorem index_of_eligible {m d : ℕ} {x : ℝ} (hm : 0 < m)
    (hc : d ≡ 1 [MOD m]) (hi : (d : ℝ) ∈ Set.Ioo 1 (exp x)) :
    ∃ k ∈ Icc 1 ⌊exp x⌋₊, d = m * k + 1 := by
  have hd : 1 < d := by exact_mod_cast hi.1
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hd.le).mp hc.symm
  have hkm := Nat.le_mul_of_pos_left k hm
  have hd' := Nat.le_floor hi.2.le
  refine ⟨k, mem_Icc.mpr ⟨?_, by omega⟩, by omega⟩
  by_contra! h
  have : k = 0 := by omega
  simp [this] at hk
  omega

theorem eligible_periodic (m : ℕ) (x : ℝ) {P : ℕ} (h : ⌊exp x⌋₊ ≤ P) :
    Function.Periodic (Eligible m x) P.factorial := by
  intro n
  apply propext
  unfold Eligible
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hi
  have hd : 1 < d := by exact_mod_cast hi.1
  exact (Nat.dvd_add_iff_left (Nat.dvd_factorial (by omega : 0 < d)
    ((Nat.le_floor hi.2.le).trans h))).symm

theorem count_bound {m : ℕ} (hm : 0 < m) (x : ℝ) {P : ℕ} (hP : 0 < P)
    (hdiv : ∀ k ∈ Icc 1 ⌊exp x⌋₊, m * k + 1 ∣ P)
    [DecidablePred (Eligible m x)] :
    (Nat.count (Eligible m x) P : ℝ) / P ≤
      ∑ k ∈ Icc 1 ⌊exp x⌋₊, (1 : ℝ) / (m * k + 1 : ℕ) := by
  let s := Icc 1 ⌊exp x⌋₊
  let A (k : ℕ) := (range P).filter fun n => m * k + 1 ∣ n
  have hsub : (range P).filter (Eligible m x) ⊆ s.biUnion A := by
    intro n hn
    obtain ⟨hn, d, hc, hi, hd⟩ := mem_filter.mp hn
    obtain ⟨k, hk, rfl⟩ := index_of_eligible hm hc hi
    exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨hn, hd⟩⟩
  have hle : Nat.count (Eligible m x) P ≤ ∑ k ∈ s, P / (m * k + 1) := by
    rw [Nat.count_eq_card_filter_range]
    exact (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun k hk => multiples_bound (hdiv k hk)))
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hPr.le).trans ?_
  rw [Nat.cast_sum, Finset.sum_div]
  apply sum_le_sum
  intro k hk
  rw [Nat.cast_div (hdiv k hk) (by positivity)]
  field_simp
  <;> exact le_rfl

theorem exists_density (m : ℕ) (α : ℝ) :
    ∃ D, Set.HasDensity {n | Eligible m ((m : ℝ) ^ α) n} D := by
  classical
  exact ⟨_, periodic_density _ (Nat.factorial_pos _) (eligible_periodic m _ le_rfl)⟩

noncomputable def density (m : ℕ) (α : ℝ) : ℝ := (exists_density m α).choose

end Density697

-- The upstream δ chooses a witness using an unproved existence result.
-- In the OMA namespace we prove the same theorem with our own existence
-- proof. The choices are definitionally equal by proof irrelevance.
namespace OMA.Erdos697.erdos_697.variants

open Density697

theorem delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) :
    density m α < ((m : ℝ) ^ α + 1) / m := by
  classical
  let x := (m : ℝ) ^ α
  let N := ⌊exp x⌋₊
  -- The factorial is a common period even for the enlarged family of divisors.
  have hN : N ≤ m * N + 1 := (Nat.le_mul_of_pos_left N hm).trans (Nat.le_succ _)
  have hp := eligible_periodic m x hN
  have hP := Nat.factorial_pos (m * N + 1)
  have hd : density m α = (Nat.count (Eligible m x) (m * N + 1).factorial : ℝ) /
      (m * N + 1).factorial :=
    tendsto_nhds_unique (exists_density m α).choose_spec (periodic_density _ hP hp)
  rw [hd]
  refine lt_of_le_of_lt (count_bound hm x hP ?_) (reciprocal_bound hm (by positivity))
  intro k hk
  exact Nat.dvd_factorial (Nat.succ_pos _) (Nat.add_le_add_right
    (Nat.mul_le_mul_left m (mem_Icc.mp hk).2) 1)

end OMA.Erdos697.erdos_697.variants

-- Check against the upstream type outside the OMA namespace.
example : type_of% @Erdos697.erdos_697.variants.delta_lt :=
  OMA.Erdos697.erdos_697.variants.delta_lt

theorem OMA.solution : type_of% @Erdos697.erdos_697.variants.delta_lt := by
  exact OMA.Erdos697.erdos_697.variants.delta_lt
