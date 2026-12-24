import OMAStatements.S_mo_490440

-- Problem: mo-490440
-- Credit: @apullin

open OMA.S_mo_490440
open scoped Topology

private theorem omega_skew {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) :
    stdOmega u v = -stdOmega v u := by
  simp [stdOmega, mul_comm, neg_sub]

private theorem omega_I {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) :
    stdOmega (-stdI u) v = stdOmega u (stdI v) := by
  simp [stdOmega, stdI, Finset.sum_neg_distrib, sub_neg_eq_add, add_comm]

private theorem cone_length {c α ε : ℝ} (hc : 0 < c) (ha : -1 < α)
    (he : 0 < ε) (he1 : ε < 1) :
    (∫ r in ε..(1 : ℝ), Real.sqrt (hCon c α r)) =
      Real.sqrt c * (1 - ε ^ (α + 1)) / (α + 1) ∧
    Real.sqrt c * (1 - ε ^ (α + 1)) / (α + 1) < Real.sqrt c / (α + 1) := by
  constructor
  · calc
      _ = ∫ r in ε..(1 : ℝ), Real.sqrt c * r ^ α := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le he1.le]
        intro r hr
        have hp : 0 < r := he.trans_le hr.1
        dsimp only [hCon]
        rw [Real.sqrt_mul hc.le, mul_comm 2 α, Real.rpow_mul hp.le,
          Real.rpow_two, Real.sqrt_sq (Real.rpow_nonneg hp.le α)]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (.inl ha), Real.one_rpow,
          mul_div_assoc]
  · apply div_lt_div_of_pos_right _ (by linarith)
    exact (mul_lt_mul_of_pos_left (sub_lt_self 1 (Real.rpow_pos_of_pos he _))
      (Real.sqrt_pos.2 hc)).trans_eq (mul_one _)

private theorem cone_flat {c ε : ℝ} (α : ℝ) (hc : 0 < c) (he : 0 < ε) :
    HasDerivAt (fun s : ℝ => s * (deriv (hCon c α) s / hCon c α s)) 0 ε := by
  apply (hasDerivAt_const ε (2 * α)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds he] with s hs
  have hd := (Real.hasDerivAt_rpow_const (p := 2 * α) (.inl hs.ne')).const_mul c
  have hp := Real.rpow_pos_of_pos hs (2 * α)
  unfold hCon
  erw [hd.deriv, Real.rpow_sub_one hs.ne']
  field_simp

-- Compare with the cone of exponent -1/2 using log (r⁻¹) ≤ r⁻¹ - 1.
private theorem log_length {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) (he1 : ε < 1) :
    (∫ r in ε..(1 : ℝ), Real.sqrt (hLog c r)) ≤ 2 * Real.sqrt c := by
  have pos : ∀ x ∈ Set.uIcc ε 1, 0 < x := by
    rw [Set.uIcc_of_le he1.le]
    exact fun _ hx => he.trans_le hx.1
  obtain ⟨eq, lt⟩ := cone_length (α := -1 / 2) hc (by norm_num) he he1
  refine le_trans (b := ∫ r in ε..(1 : ℝ), Real.sqrt (hCon c (-1 / 2) r)) ?_ ?_
  · apply intervalIntegral.integral_mono_on he1.le
    · apply ContinuousOn.intervalIntegrable
      exact (continuousOn_const.mul (continuousOn_id.log fun x hx => (pos x hx).ne')).sqrt
    · apply ContinuousOn.intervalIntegrable
      exact (continuousOn_const.mul
        (continuousOn_id.rpow_const fun x hx => .inl (pos x hx).ne')).sqrt
    · intro r hr
      have hp := he.trans_le hr.1
      apply Real.sqrt_le_sqrt
      unfold hLog hCon
      rw [show (2 : ℝ) * (-1 / 2) = -1 by norm_num, Real.rpow_neg_one, neg_mul, ← mul_neg]
      apply mul_le_mul_of_nonneg_left _ hc.le
      rw [← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans (sub_le_self _ zero_le_one)
  · rw [eq]
    exact lt.le.trans_eq (by ring)

private theorem log_radial (c : ℝ) {s : ℝ} (hs : 0 < s) :
    s * deriv (hLog c) s = -c := by
  have hd : HasDerivAt (hLog c) (-c * s⁻¹) s :=
    (Real.hasDerivAt_log hs.ne').const_mul (-c)
  rw [hd.deriv]
  field_simp

private theorem log_model {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (hr1 : r < 1) :
    0 < hLog c r ∧ HasDerivAt (fun s : ℝ => s * deriv (hLog c) s) 0 r ∧
    HasDerivAt (fun s : ℝ => s * (deriv (hLog c) s / hLog c s))
      (-1 / (r * Real.log r ^ 2)) r ∧
    -(1 / (2 * hLog c r * r)) * (-1 / (r * Real.log r ^ 2)) =
      1 / (2 * c * r ^ 2 * (-Real.log r) ^ 3) ∧
    0 < 1 / (2 * c * r ^ 2 * (-Real.log r) ^ 3) := by
  have hl := Real.log_neg hr hr1
  refine ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos hc) hl, ?_, ?_, ?_, ?_⟩
  · apply (hasDerivAt_const r (-c)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with s hs using log_radial c hs
  · rw [show -1 / (r * Real.log r ^ 2) = -r⁻¹ / Real.log r ^ 2 by ring]
    apply ((Real.hasDerivAt_log hr.ne').inv hl.ne).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with s hs
    dsimp only [Pi.inv_apply]
    rw [← mul_div_assoc, log_radial c hs, hLog, div_mul_eq_div_div, div_self (neg_ne_zero.mpr hc.ne'), one_div]
  · unfold hLog
    have hn := hl.ne
    field_simp
    <;> ring
  · have h := neg_pos.mpr hl
    positivity

theorem OMA.solution : type_of% @OMA.S_mo_490440.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n T hsym hi hw
    dsimp only
    have swap (X Y Z) : stdOmega (T X Y) Z = stdOmega (T X Z) Y := by
      rw [add_eq_zero_iff_eq_neg.mp (hw X Y Z), omega_skew Y, neg_neg]
    intro X Y Z
    refine ⟨by rw [hsym X Y], swap X Y Z, ?_, ?_, ?_⟩
    · rw [hsym X Y, swap Y X Z]
    · rw [swap X Y Z, hsym X Z, swap Z X Y]
    · rw [← neg_eq_of_add_eq_zero_left (add_comm _ _ |>.trans (hi X Y)), omega_I]
  · intro n X Y Z
    simp [stdI, stdOmega]
  · exact fun _ _ hc hr h1 => log_model hc hr h1
  · exact fun _ _ hc he h1 => log_length hc he h1
  · intro c α ε hc ha he h1
    exact ⟨mul_pos hc (Real.rpow_pos_of_pos he _), cone_flat α hc he,
      cone_length hc ha he h1⟩
  · intro h hx hy hxx hyy hh harm
    dsimp only
    rw [harm, mul_zero, sub_zero]
    refine ⟨by positivity, ?_⟩
    rw [div_eq_zero_iff, or_iff_left (by positivity)]
    constructor
    · intro hsq
      constructor <;> nlinarith [sq_nonneg hx, sq_nonneg hy]
    · rintro ⟨rfl, rfl⟩
      norm_num

