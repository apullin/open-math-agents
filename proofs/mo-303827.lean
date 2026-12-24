import OMAStatements.S_mo_303827

-- Problem: mo-303827
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_303827

private lemma centered {m : ℕ} (v r : Fin m → ℝ) (hv : 0 < volTotal m v) :
    ∑ i, (r i - avgScal m v r) * v i = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hv.ne').symm

private lemma variation {m : ℕ} (v r d : Fin m → ℝ) (b n : ℝ)
    (hc : ∑ i, (r i - b) * v i = 0) (hd : ∑ i, v i * d i = 0) :
    ∑ i, ((r i * (r i - b) + d i) * v i +
      r i * (-(n / 2) * (r i - b) * v i)) =
      -((n - 2) / 2) * ∑ i, (r i - b) ^ 2 * v i := by
  calc
    _ = ∑ i, (-((n - 2) / 2) * ((r i - b) ^ 2 * v i) +
        (-((n - 2) / 2) * b) * ((r i - b) * v i) + v i * d i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hc, hd, mul_zero, add_zero, add_zero]

private lemma variance_zero {m : ℕ} (v r : Fin m → ℝ) (b : ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, (r i - b) ^ 2 * v i) = 0 ↔ ∀ i, 0 < v i → r i = b := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hv i))]
  constructor
  · intro h i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (h i (Finset.mem_univ i))).resolve_right hi.ne'))
  · intro h i _
    rcases (hv i).eq_or_lt with hi | hi
    · rw [← hi, mul_zero]
    · simp [h i hi]

private lemma scale_energy (n m : ℕ) (v r : Fin m → ℝ) (t : ℝ)
    (hn : 3 ≤ n) (hv : 0 < volTotal m v) (ht : 0 < t) :
    yamabeEnergy n m (fun i => t ^ ((n : ℝ) / 2) * v i) (fun i => t⁻¹ * r i) =
      yamabeEnergy n m v r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n : ℝ) / 2 * ((n - 2 : ℝ) / n) = (n : ℝ) / 2 - 1 := by
    field_simp
  have hnum : ∑ i, t⁻¹ * r i * (t ^ ((n : ℝ) / 2) * v i) =
      (t ^ ((n : ℝ) / 2) / t) * ∑ i, r i * v i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold volTotal at hv
  unfold yamabeEnergy volTotal
  rw [hnum, ← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg ht.le _) hv.le,
    ← Real.rpow_mul ht.le, he, Real.rpow_sub_one ht.ne']
  exact mul_div_mul_left _ _ (by positivity)

private lemma scalar_ode (x b t : ℝ) (hx : 0 < x) (hb : 0 < b)
    (ht : 0 < 1 + (b / x - 1) * Real.exp (b * t)) :
    let y := fun s : ℝ => b / (1 + (b / x - 1) * Real.exp (b * s))
    y 0 = x ∧ HasDerivAt y (y t * (y t - b)) t ∧ (x = b → y t = b) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
    field_simp
  · have h := (((hasDerivAt_id' t).const_mul b).exp.const_mul (b / x - 1)).const_add 1
    convert (hasDerivAt_const t b).div h ht.ne' using 1 <;> try rfl
    generalize b / x - 1 = c at ht ⊢
    field_simp
    ring
  · rintro rfl
    simp [hx.ne']

private lemma scale_quot (n m : ℕ) (a w : Fin m → ℝ) (c : Fin m → Fin m → ℝ)
    (u : Fin m → ℝ) (t : ℝ) (hn : 3 ≤ n) (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) :
    yamabeQuot n m a w c (fun i => t * u i) = yamabeQuot n m a w c u := by
  let p := 2 * (n : ℝ) / ((n : ℝ) - 2)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : p * (((n : ℝ) - 2) / n) = 2 := by
    have h : (0 : ℝ) < n := by linarith
    have h' : 0 < (n : ℝ) - 2 := by linarith
    unfold p
    field_simp
  have hsum : 0 ≤ ∑ i, w i * |u i| ^ p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (abs_nonneg _) _)
  have hden : ∑ i, w i * |t * u i| ^ p = t ^ p * ∑ i, w i * |u i| ^ p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
    ring
  have hsq (x y : ℝ) : x * (t * y) ^ 2 = t ^ 2 * (x * y ^ 2) := by ring
  unfold yamabeQuot
  rw [hden, Real.mul_rpow (Real.rpow_nonneg ht.le p) hsum, ← Real.rpow_mul ht.le,
    hp, Real.rpow_two]
  simp only [← mul_sub, hsq, ← Finset.mul_sum, ← mul_add]
  exact mul_div_mul_left _ _ (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_303827.main := by
  refine ⟨scale_energy, ?_, scalar_ode, scale_quot⟩
  intro n m V R D t hn hvol hv hd hV hR
  dsimp only
  have hc := centered (V t) (R t) hvol
  have htotal : HasDerivAt (fun s => volTotal m (V s)) 0 t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hV i)
    simp only [mul_assoc, ← Finset.mul_sum, hc, mul_zero] at h
    exact h
  have hnum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hR i).fun_mul (hV i))
  rw [variation (V t) (R t) D _ n hc hd] at hnum
  let q := ((n : ℝ) - 2) / n
  have hpos : 0 < volTotal m (V t) ^ q := Real.rpow_pos_of_pos hvol _
  refine ⟨htotal, ?_, ?_, ?_, ?_⟩
  · have hden := htotal.rpow_const (p := q) (Or.inl hvol.ne')
    simp only [zero_mul] at hden
    convert hnum.div hden hpos.ne' using 1 <;> try rfl
    simp only [mul_zero, sub_zero, sq]
    rw [mul_div_mul_right _ _ hpos.ne']
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hv i))) hpos.le
  · intro hn3
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hk : -(((n : ℝ) - 2) / 2) ≠ 0 := by linarith
    unfold q at hpos
    simp only [div_eq_zero_iff, mul_eq_zero, hk, hpos.ne', false_or, or_false]
    exact variance_zero (V t) (R t) _ hv
  · rintro rfl
    norm_num
