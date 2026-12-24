import OMAStatements.S_mo_495502

-- Problem: mo-495502
-- Credit: @apullin

open MeasureTheory Filter Set Real OMA.S_mo_495502
open scoped Topology
noncomputable section

private lemma ftcRight {f g : ℝ → ℝ} {a b : ℝ}
    (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) (hb : Tendsto f atTop (𝓝 b))
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt f (g t) t)
    (hp : ∀ t : ℝ, 0 < t → 0 ≤ g t) :
    (∫ t in Ioi (0 : ℝ), g t) = b - a := by
  let F := Function.update f 0 a
  have hF : ∀ t : ℝ, 0 < t → F t = f t :=
    fun _ ht => Function.update_of_ne ht.ne' _ _
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show F 0 = a by simp [F]]
    exact ha.congr' (eventually_mem_nhdsWithin.mono fun t ht => (hF t ht).symm)
  have hd' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (g t) t := by
    intro t ht
    exact (hd t ht).congr_of_eventuallyEq ((lt_mem_nhds ht).mono hF)
  simpa [F] using integral_Ioi_of_hasDerivAt_of_nonneg hc hd' hp
    (hb.congr' ((eventually_gt_atTop 0).mono fun t ht => (hF t ht).symm))

private def gaussianP (x : ℝ) := (∫ y in (0 : ℝ)..x, exp (-1 * y ^ 2)) / √π

private lemma gaussDeriv (x : ℝ) :
    HasDerivAt gaussianP (exp (-1 * x ^ 2) / √π) x := by
  have hc : Continuous (fun y : ℝ => exp (-1 * y ^ 2)) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const _

private lemma gaussLimits :
    Tendsto gaussianP atTop (𝓝 (1 / 2)) ∧ Tendsto gaussianP atBot (𝓝 (-(1 / 2))) := by
  have hi := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  have h1 := (intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn tendsto_id).div_const (√π)
  have h2 := (intervalIntegral_tendsto_integral_Iic 0 hi.integrableOn tendsto_id).neg.div_const (√π)
  have h := integral_add_compl (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))) hi
  rw [compl_Ioi, integral_gaussian_Ioi, integral_gaussian, div_one] at h
  have hp : √π ≠ 0 := by positivity
  rw [integral_gaussian_Ioi, div_one, show √π / 2 / √π = 1 / 2 by field_simp] at h1
  rw [show (∫ y in Iic (0 : ℝ), exp (-1 * y ^ 2)) = √π / 2 by linarith,
      show -(√π / 2) / √π = -(1 / 2) by field_simp] at h2
  refine ⟨h1, h2.congr fun t => ?_⟩
  simp only [gaussianP, id_eq, intervalIntegral.integral_symm t 0, neg_neg]

private def heatP (m x t : ℝ) := exp (m * x) * gaussianP (m * √t + x / 2 * (√t)⁻¹)


private lemma heatDeriv (m x t : ℝ) (ht : 0 < t) :
    HasDerivAt (heatP m x) ((m - x / (2 * t)) * heatKernel1D m x t) t := by
  have hs : 0 < √t := by positivity
  have hr := (hasDerivAt_id' t).sqrt ht.ne'
  have hd := ((gaussDeriv _).comp t ((hr.const_mul m).add
    ((hr.inv hs.ne').const_mul (x / 2)))).const_mul (exp (m * x))
  convert hd using 1
  all_goals try rfl
  dsimp only [Pi.add_apply, Pi.inv_apply]
  have he : m * x + -1 * (m * √t + x / 2 * (√t)⁻¹) ^ 2 =
      -(x ^ 2) / (4 * t) - m ^ 2 * t := by
    field_simp
    rw [Real.sq_sqrt ht.le]
    ring
  unfold heatKernel1D
  rw [← he, Real.exp_add, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
    show √(4 : ℝ) = 2 by norm_num, Real.sq_sqrt ht.le]
  field_simp
  ring

private lemma heatLimits (m x : ℝ) (hm : 0 < m) (hx : 0 < x) :
    (∀ z, Tendsto (heatP m z) atTop (𝓝 (exp (m*z) * (1/2)))) ∧
    Tendsto (heatP m x) (𝓝[>] 0) (𝓝 (exp (m*x) * (1/2))) ∧
    Tendsto (heatP m (-x)) (𝓝[>] 0) (𝓝 (exp (m*(-x)) * (-(1/2)))) := by
  have hs : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun t ht =>
      Real.sqrt_pos_of_pos ht⟩
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have h0 := (tendsto_nhdsWithin_iff.mp hs).1.const_mul m
  have hi := tendsto_inv_nhdsGT_zero.comp hs
  refine ⟨fun z => ?_, ?_, ?_⟩
  · exact (gaussLimits.1.comp ((Real.tendsto_sqrt_atTop.const_mul_atTop hm).atTop_add
      ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (z/2)))).const_mul _
  · exact (gaussLimits.1.comp (h0.add_atTop (hi.const_mul_atTop
      (show 0 < x / 2 by positivity)))).const_mul _
  · exact (gaussLimits.2.comp (h0.add_atBot (hi.const_mul_atTop_of_neg
      (show -x / 2 < 0 by linarith)))).const_mul _

private lemma heatPositive (m x : ℝ) (hm : 0 < m) (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), heatKernel1D m x t) = exp (-m * x) / (2 * m) ∧
    (∫ t in Ioi (0 : ℝ), (x / (2 * t)) * heatKernel1D m x t) =
      exp (-m * x) / 2 := by
  obtain ⟨hi, hp, hn⟩ := heatLimits m x hm hx
  have hd (t : ℝ) (ht : 0 < t) := heatDeriv m x t ht
  have hd' (t : ℝ) (ht : 0 < t) := heatDeriv m (-x) t ht
  have he (t : ℝ) : heatKernel1D m (-x) t = heatKernel1D m x t := by
    simp [heatKernel1D]
  constructor
  · rw [ftcRight ((hn.add hp).div_const (2*m)) (((hi (-x)).add (hi x)).div_const (2*m))]
    · rw [mul_neg, neg_mul]
      ring
    · intro t ht
      convert ((hd' t ht).add (hd t ht)).div_const (2*m) using 1 <;> try rfl
      rw [he]
      field_simp
      ring
    · intro t ht
      unfold heatKernel1D
      positivity
  · rw [ftcRight ((hn.sub hp).div_const 2) (((hi (-x)).sub (hi x)).div_const 2)]
    · rw [mul_neg, neg_mul]
      ring
    · intro t ht
      convert ((hd' t ht).sub (hd t ht)).div_const 2 using 1 <;> try rfl
      rw [he]
      ring
    · intro t ht
      unfold heatKernel1D
      positivity

private lemma heatBoth (m x : ℝ) (hm : 0 < m) (hx : x ≠ 0) :
    (∫ t in Ioi (0 : ℝ), heatKernel1D m x t) = exp (-m * |x|) / (2 * m) ∧
    (∫ t in Ioi (0 : ℝ), (-x / (2 * t)) * heatKernel1D m x t) =
      -(if 0 < x then (1 : ℝ) else -1) * (exp (-m * |x|) / 2) := by
  rcases hx.lt_or_gt with h | h
  · simpa [abs_of_neg h, h.not_gt, heatKernel1D] using heatPositive m (-x) hm (neg_pos.mpr h)
  · obtain ⟨h1,h2⟩ := heatPositive m x hm h
    simp [abs_of_pos h, h, h1, neg_div, integral_neg, h2]

private lemma mode (l : ℝ) (hl : l ≠ 0) :
    IntegrableOn (fun t : ℝ => exp (-t * l ^ 2)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), exp (-t * l ^ 2)) = (l ^ 2)⁻¹ ∧
    (∫ t in Ioi (0 : ℝ), l * exp (-t * l ^ 2)) = l⁻¹ := by
  have hn : -(l ^ 2) < 0 := neg_neg_of_pos (sq_pos_of_ne_zero hl)
  have he (t : ℝ) : -t * l ^ 2 = -(l ^ 2) * t := by ring
  simp only [he, integrableOn_exp_mul_Ioi hn, true_and, integral_const_mul,
    integral_exp_mul_Ioi hn, mul_zero, exp_zero]
  constructor <;> field_simp

open Matrix
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

private def diagC (U : Mat n) (l : Fin n → ℝ) := U * diagonal l * Uᵀ

private lemma diagC_mul {U : Mat n} (hu : Uᵀ * U = 1) (a b : Fin n → ℝ) :
    diagC U a * diagC U b = diagC U (fun i => a i * b i) := by
  unfold diagC
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᵀ, hu, Matrix.mul_one,
    Matrix.mul_assoc U, diagonal_mul_diagonal]

private lemma diagC_inv {U : Mat n} (hu : Uᵀ * U = 1) (hv : U * Uᵀ = 1)
    (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) :
    (diagC U a)⁻¹ = diagC U (fun i => (a i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagC_mul hu]
  simp [diagC, ha, hv]

private lemma diagC_entry (U : Mat n) (a : Fin n → ℝ) (i j : Fin n) :
    diagC U a i j = ∑ k, U i k * a k * U j k := by
  simp only [diagC, Matrix.mul_apply, transpose_apply, diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma diagC_integral (U : Mat n) (f : ℝ → Fin n → ℝ)
    (hf : ∀ k, IntegrableOn (fun t => f t k) (Ioi (0 : ℝ)))
    (i j : Fin n) :
    (∫ t in Ioi (0 : ℝ), diagC U (f t) i j) =
    diagC U (fun k => ∫ t in Ioi (0 : ℝ), f t k) i j := by
  simp only [diagC_entry]
  rw [integral_finsetSum]
  · simp only [integral_mul_const, integral_const_mul]
  · intro k _
    exact ((hf k).const_mul _).mul_const _

private lemma diagC_deriv (U : Mat n) (l : Fin n → ℝ) (t : ℝ) (i j : Fin n) :
    deriv (fun s => diagC U (fun k => exp (-s * l k ^ 2)) i j) t =
    -diagC U (fun k => (l k * l k) * exp (-t * l k ^ 2)) i j := by
  simp only [diagC_entry, ← Finset.sum_neg_distrib]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro k _
  convert (((((hasDerivAt_id' t).neg.mul_const (l k ^ 2)).exp).const_mul
    (U i k)).mul_const (U j k)) using 1 <;> try rfl
  simp only [Pi.neg_apply]
  ring

private lemma spectral :     (∀ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℝ),
      D.transpose = D → IsUnit D.det →
      ∃ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
        D = U * Matrix.diagonal lam * U.transpose ∧
        (∀ k, lam k ≠ 0) ∧
        let H (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
          U * Matrix.diagonal (fun k => Real.exp (-t * (lam k) ^ 2)) * U.transpose
        H 0 = 1 ∧
        (∀ (t : ℝ) (i j : Fin n),
          deriv (fun s => H s i j) t = -(D * D * H t) i j) ∧
        (∀ i j : Fin n,
          (∫ t in Set.Ioi (0 : ℝ), H t i j) = (D * D)⁻¹ i j) ∧
        (∀ i j : Fin n,
          (∫ t in Set.Ioi (0 : ℝ), (D * H t) i j) = D⁻¹ i j) ∧
        D * (D * D)⁻¹ = D⁻¹) := by
  intro n D hD hdet
  have h : D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hD]
  let U : Mat n := h.eigenvectorUnitary
  let l := h.eigenvalues
  have hu : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.1
  have hv : U * Uᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.2
  have hd : D = diagC U l := by
    simpa [diagC, U, l, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h.spectral_theorem
  have hl : ∀ k, l k ≠ 0 := by
    intro k hk
    apply hdet.ne_zero
    rw [h.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [show h.eigenvalues k = 0 from hk])
  refine ⟨U, l, hu, hv, hd, hl, ?_⟩
  let f := fun (t : ℝ) (k : Fin n) => exp (-t * l k ^ 2)
  change diagC U (f 0) = 1 ∧ _
  have hsq : D * D = diagC U (fun k => l k * l k) := by rw [hd, diagC_mul hu]
  refine ⟨by simp [diagC, f, hv], ?_, ?_, ?_, ?_⟩
  · intro t i j
    change deriv (fun s => diagC U (f s) i j) t = -(D * D * diagC U (f t)) i j
    rw [hsq, diagC_mul hu]
    exact diagC_deriv U l t i j
  · intro i j
    change (∫ t in Ioi (0 : ℝ), diagC U (f t) i j) = _
    rw [hsq, diagC_inv hu hv _ (fun k => mul_ne_zero (hl k) (hl k)),
      diagC_integral U f (fun k => (mode _ (hl k)).1)]
    simp only [f, fun k => (mode _ (hl k)).2.1, ← sq]
  · intro i j
    change (∫ t in Ioi (0 : ℝ), (D * diagC U (f t)) i j) = _
    simp only [hd, diagC_mul hu]
    rw [diagC_inv hu hv l hl, diagC_integral U (fun t k => l k * f t k)
      (fun k => ((mode _ (hl k)).1.const_mul _))]
    simp only [f, fun k => (mode _ (hl k)).2.2]
  · rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

private lemma radPos {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < radialNorm x := by
  apply Real.sqrt_pos_of_pos
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

private lemma radSq {d : ℕ} (x : Fin d → ℝ) :
    radialNorm x ^ 2 = ∑ k, x k ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma radDeriv {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) (i : Fin d) (e : ℝ) :
    HasDerivAt (fun s => radialNorm (Function.update x i s) ^ e)
      (e * x i * radialNorm x ^ (e - 2)) (x i) := by
  have hp := radPos hx
  have hf : HasDerivAt (fun s => ∑ k, (Function.update x i s k) ^ 2)
      (2 * x i) (x i) := by
    have h : ∀ k ∈ (Finset.univ : Finset (Fin d)), HasDerivAt
        (fun s => Function.update x i s k ^ 2) (if k = i then 2 * x i else 0) (x i) := by
      intro k _
      by_cases hk : k = i
      · subst k
        simpa using (hasDerivAt_id' (x i)).fun_pow 2
      · simp [Function.update_of_ne hk, hk, hasDerivAt_const]
    simpa using HasDerivAt.fun_sum h
  have hn : 0 < ∑ k, x k ^ 2 := by rw [← radSq]; positivity
  have hs : HasDerivAt (fun s => radialNorm (Function.update x i s))
      (2 * x i / (2 * radialNorm x)) (x i) := by
    simpa [radialNorm] using hf.sqrt (by simpa using hn.ne')
  have hh := hs.rpow_const (p := e) (Or.inl (by simpa using hp.ne'))
  convert hh using 1 <;> try rfl
  rw [Function.update_eq_self, show e - 1 = e - 2 + 1 by ring, Real.rpow_add hp, Real.rpow_one]
  field_simp

private lemma radial : (∀ (d : ℕ) (x : Fin d → ℝ), 3 ≤ d → x ≠ 0 →
      let G : (Fin d → ℝ) → ℝ := fun y => (radialNorm y) ^ ((2 : ℝ) - (d : ℝ))
      let pG (i : Fin d) (y : Fin d → ℝ) : ℝ :=
        deriv (fun s : ℝ => G (Function.update y i s)) (y i)
      (∀ i : Fin d, pG i x = ((2 : ℝ) - (d : ℝ)) * x i * (radialNorm x) ^ (-(d : ℝ))) ∧
      (∑ i : Fin d, deriv (fun s : ℝ => pG i (Function.update x i s)) (x i)) = 0 ∧
      Real.sqrt (∑ i : Fin d, (pG i x) ^ 2) =
        ((d : ℝ) - 2) * (radialNorm x) ^ ((1 : ℝ) - (d : ℝ))) := by
  intro d x hd hx G pG
  have hp := radPos hx
  have hgrad (y : Fin d → ℝ) (hy : y ≠ 0) (i : Fin d) :
      pG i y = (2 - (d : ℝ)) * y i * radialNorm y ^ (-(d : ℝ)) := by
    simpa only [show (2 : ℝ) - d - 2 = -d by ring] using
      (radDeriv hy i (2 - (d : ℝ))).deriv
  refine ⟨hgrad x hx, ?_, ?_⟩
  · have hsecond (i : Fin d) :
        deriv (fun s => pG i (Function.update x i s)) (x i) =
          (2 - (d : ℝ)) * (radialNorm x ^ (-(d : ℝ)) +
            (-(d : ℝ)) * (x i) ^ 2 * radialNorm x ^ (-(d : ℝ) - 2)) := by
      have he : (fun s => pG i (Function.update x i s)) =ᶠ[𝓝 (x i)]
          fun s => (2 - (d : ℝ)) * (s * radialNorm (Function.update x i s) ^ (-(d : ℝ))) := by
        have hc : Continuous (fun s => Function.update x i s) := by fun_prop
        filter_upwards [hc.continuousAt.eventually_ne (show Function.update x i (x i) ≠ 0 by
          simpa using hx)] with s hs
        rw [hgrad _ hs, Function.update_self, mul_assoc]
      rw [he.deriv_eq, (((hasDerivAt_id' (x i)).fun_mul
        (radDeriv hx i (-(d : ℝ)))).const_mul (2 - (d : ℝ))).deriv]
      simp only [Function.update_eq_self]
      ring
    simp only [hsecond, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← radSq]
    rw [Real.rpow_sub hp, Real.rpow_two]
    field_simp
    ring
  · simp only [hgrad x hx, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum, ← radSq]
    rw [← mul_pow, ← mul_pow, Real.sqrt_sq_eq_abs, abs_mul, abs_mul,
      abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hp _),
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (show 2 ≤ d by omega))),
      sub_eq_add_neg (1 : ℝ), Real.rpow_add hp, Real.rpow_one]
    ring

private lemma greenDeriv (m x : ℝ) (hx : x ≠ 0) (i j : Fin 2) :
    deriv (fun y => diracGreen1D m y i j) x =
      (-m * (if 0 < x then 1 else -1)) * diracGreen1D m x i j := by
  let s : ℝ := if 0 < x then 1 else -1
  let c : ℝ := ![![1, s], ![-s, -1]] i j
  have he : (fun y => diracGreen1D m y i j) =ᶠ[𝓝 x]
      fun y => exp (-m * (s * y)) / 2 * c := by
    rcases hx.lt_or_gt with h | h
    · filter_upwards [gt_mem_nhds h] with y hy
      simp [diracGreen1D, c, s, h.not_gt, hy.not_gt, abs_of_neg hy]
      fin_cases i <;> fin_cases j <;> simp
    · filter_upwards [lt_mem_nhds h] with y hy
      simp [diracGreen1D, c, s, h, hy, abs_of_pos hy]
      fin_cases i <;> fin_cases j <;> simp
  rw [he.deriv_eq, he.eq_of_nhds]
  rw [((((((hasDerivAt_id' x).const_mul s).const_mul (-m)).exp).div_const 2).mul_const c).deriv]
  dsimp only [s]
  ring

private lemma green : (∀ (m x : ℝ), 0 < m → x ≠ 0 →
      diracOp1D m (diracGreen1D m) x = 0 ∧
      (∀ i j : Fin 2,
        |diracGreen1D m x i j -
          (1 / 2 : ℝ) * ![![1, if 0 < x then 1 else -1],
                          ![-(if 0 < x then 1 else -1), -1]] i j| ≤
        (m / 2) * |x|)) := by
  intro m x hm hx
  constructor
  · unfold diracOp1D
    simp only [greenDeriv m x hx]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diracGreen1D] <;> split <;> ring
  · have hle : |exp (-m * |x|) / 2 - 1 / 2| ≤ m / 2 * |x| := by
      have h0 : -m * |x| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [Real.add_one_le_exp (-m * |x|), Real.exp_le_one_iff.mpr h0,
        mul_nonneg hm.le (abs_nonneg x)]
    intro i j
    let s : ℝ := if 0 < x then 1 else -1
    let c : ℝ := ![![1, s], ![-s, -1]] i j
    have hc : |c| = 1 := by
      fin_cases i <;> fin_cases j <;> simp [c, s] <;> split <;> norm_num
    change |exp (-m * |x|) / 2 * c - 1 / 2 * c| ≤ _
    rw [← sub_mul, abs_mul, hc, mul_one]
    exact hle

private lemma jump : (∀ (m : ℝ), 0 < m →
      Filter.Tendsto (diracGreen1D m) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((1 / 2 : ℝ) • ![![1, 1], ![-1, -1]])) ∧
      Filter.Tendsto (diracGreen1D m) (nhdsWithin 0 (Set.Iio 0))
        (nhds ((1 / 2 : ℝ) • ![![1, -1], ![1, -1]])) ∧
      ((1 / 2 : ℝ) • ![![(1 : ℝ), 1], ![-1, -1]] -
       (1 / 2 : ℝ) • ![![(1 : ℝ), -1], ![1, -1]] = ![![0, 1], ![-1, 0]])) := by
  intro m _
  have hc : Tendsto (fun x : ℝ => exp (-m * |x|) / 2) (𝓝 0) (𝓝 (1/2)) := by
    simpa using (show Continuous (fun x : ℝ => exp (-m * |x|) / 2) by fun_prop).tendsto 0
  refine ⟨?_, ?_, ?_⟩
  · refine ((hc.mono_left nhdsWithin_le_nhds).smul
      (tendsto_const_nhds (x := (![![1, 1], ![-1, -1]] : Fin 2 → Fin 2 → ℝ)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [diracGreen1D, show 0 < x from hx]
  · refine ((hc.mono_left nhdsWithin_le_nhds).smul
      (tendsto_const_nhds (x := (![![1, -1], ![1, -1]] : Fin 2 → Fin 2 → ℝ)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [diracGreen1D, (show x < 0 from hx).not_gt]
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_495502.main := by
  exact ⟨spectral, fun l hl => (mode l hl).2, heatBoth, green, jump, radial⟩
