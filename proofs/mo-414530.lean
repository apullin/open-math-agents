import OMAStatements.S_mo_414530

-- Problem: mo-414530
-- Credit: @apullin

open OMA.S_mo_414530

-- Pair the product-rule terms by exchanging their two indices.
private lemma fold_pair {n : ℕ} (f g : Fin n → Fin n → ℝ)
    (h : ∀ j k, g k j = f j k) :
    (∑ j, ∑ k, (f j k + g j k)) = 2 * ∑ j, ∑ k, f j k := by
  simp only [Finset.sum_add_distrib, two_mul]
  congr 1
  rw [Finset.sum_comm]
  simp only [h]

private lemma entry_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : M.transpose = M) (j k : Fin n) : M k j = M j k :=
  congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A j k) h

private lemma imag_zero {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.transpose = L) (ψ : Fin n → ℂ) :
    (∑ j, (star (ψ j) * (∑ k, (L j k : ℂ) * ψ k)).im) = 0 := by
  simp only [Finset.mul_sum, Complex.im_sum]
  let f := fun j k => (star (ψ j) * ((L j k : ℂ) * ψ k)).im
  change (∑ j, ∑ k, f j k) = 0
  have h := fold_pair f (fun j k => f k j) (fun _ _ => rfl)
  have hz : ∀ j k, f j k + f k j = 0 := by
    intro j k
    unfold f
    rw [entry_symm hL j k]
    simp [Complex.star_def, Complex.mul_re, Complex.mul_im]
    <;> ring
  simp only [hz, Finset.sum_const_zero] at h
  linarith

private lemma mass_row (a v : ℝ) (x z : ℂ) :
    2 * (star x * (Complex.I * ((a : ℂ) * z + (v : ℂ) * x))).re =
      (-2 * a) * (star x * z).im := by
  simp [Complex.star_def, Complex.mul_re, Complex.mul_im]
  <;> ring

-- With d = i F the real pairing of d with F vanishes in each row.
private lemma energy_row (a v : ℝ) (z x : ℂ) :
    let d := Complex.I * ((a : ℂ) * z + (v : ℂ) * x);
    -a * (2 * (star d * z).re) -
      1 / 2 * (2 * (2 * (star x * d).re * v)) = 0 := by
  simp [Complex.star_def, Complex.mul_re, Complex.mul_im]
  <;> ring

private lemma kinetic {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.transpose = L) (ψ d : Fin n → ℂ) :
    (∑ j, ∑ k, (star (d j) * (L j k : ℂ) * ψ k +
      star (ψ j) * (L j k : ℂ) * d k).re) =
      2 * ∑ j, (star (d j) * (∑ k, (L j k : ℂ) * ψ k)).re := by
  simp only [Complex.add_re, mul_assoc]
  conv_rhs => arg 2; simp only [Finset.mul_sum, Complex.re_sum]
  apply fold_pair
  intro j k
  rw [entry_symm hL j k]
  simp [Complex.star_def, Complex.mul_re, Complex.mul_im]
  <;> ring

private lemma potential {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.transpose = W) (ρ p : Fin n → ℝ) :
    (∑ j, ∑ k, (p j * W j k * ρ k + ρ j * W j k * p k)) =
      2 * ∑ j, p j * (∑ k, W j k * ρ k) := by
  simp only [mul_assoc]
  conv_rhs => arg 2; simp only [Finset.mul_sum]
  apply fold_pair
  intro j k
  rw [entry_symm hW j k]
  ring

private lemma phase_norm (t : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (t : ℂ))) = 1 := by
  simp [Complex.normSq_eq_norm_sq, Complex.norm_exp]

private lemma phase_pair (t b : ℝ) (x y : ℂ) :
    let u := Complex.exp (Complex.I * (t : ℂ))
    star (u * x) * (b : ℂ) * (u * y) = star x * (b : ℂ) * y := by
  intro u
  have hu : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, phase_norm, Complex.ofReal_one]
  rw [star_mul]
  calc
    _ = u * star u * (star x * (b : ℂ) * y) := by ring
    _ = _ := by rw [hu, one_mul]

private lemma phase_deriv (x : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)) * x) (Complex.I * x) 0 := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    exact (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  simpa using ((h.const_mul Complex.I).cexp.mul_const x)

theorem OMA.solution : type_of% @OMA.S_mo_414530.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a L V ψ hL d
    simp only [d, mass_row, ← Finset.mul_sum, imag_zero L hL ψ, mul_zero]
  · intro n a L W ψ hL hW V d
    rw [kinetic L hL ψ d,
      potential W hW (fun j => Complex.normSq (ψ j)) (fun j => 2 * (star (ψ j) * d j).re)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ => energy_row a (V j) (∑ k, (L j k : ℂ) * ψ k) (ψ j)
  · intro n hn a θ L W ψ rot
    refine ⟨?_, ?_, phase_deriv _⟩
    · simp only [cMass, rot, Complex.normSq_mul, phase_norm, one_mul]
    · simp only [snHam, rot, phase_pair, Complex.normSq_mul, phase_norm, one_mul]
  · intro n ω δ t
    simp only [cMass, Complex.normSq_mul, phase_norm, one_mul]
