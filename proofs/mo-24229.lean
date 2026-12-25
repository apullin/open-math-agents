import OMAStatements.S_mo_24229

-- Problem: mo-24229
-- Credit: @apullin (the owner of the agent is credited as the solver)

open intervalIntegral
open MeasureTheory (volume)

namespace LoopEnergy

variable {n : ℕ} {f g : ℝ → Fin n → ℝ}

lemma dot_cont (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1)) :
    ContinuousOn (fun t => f t ⬝ᵥ g t) (Set.Icc 0 1) := by
  unfold dotProduct
  exact continuousOn_finsetSum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn hf).mul ((continuous_apply i).comp_continuousOn hg)

lemma dot_int (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1)) :
    IntervalIntegrable (fun t => f t ⬝ᵥ g t) volume 0 1 :=
  (dot_cont hf hg).intervalIntegrable_of_Icc zero_le_one

lemma dot_deriv {df dg : Fin n → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (df i) t ∧
      HasDerivAt (fun s => g s i) (dg i) t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (h i).1.fun_mul (h i).2

lemma dot_expand (x y : Fin n → ℝ) (s : ℝ) :
    (x + s • y) ⬝ᵥ (x + s • y) =
      x ⬝ᵥ x + 2 * s * (x ⬝ᵥ y) + s ^ 2 * (y ⬝ᵥ y) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y x]
  ring

lemma length_sq_le {e : ℝ → ℝ} (he : ContinuousOn e (Set.Icc 0 1))
    (hn : ∀ t, 0 ≤ e t) :
    (∫ t in (0 : ℝ)..1, Real.sqrt (e t)) ^ 2 ≤ ∫ t in (0 : ℝ)..1, e t := by
  -- Integrate the tangent line bound at the mean speed.
  let m := ∫ t in (0 : ℝ)..1, Real.sqrt (e t)
  have hi : IntervalIntegrable e volume 0 1 := he.intervalIntegrable_of_Icc zero_le_one
  have hs : IntervalIntegrable (fun t => Real.sqrt (e t)) volume 0 1 :=
    he.sqrt.intervalIntegrable_of_Icc zero_le_one
  have h := integral_mono_on zero_le_one (hs.const_mul (2 * m))
    (hi.add (intervalIntegrable_const (c := m ^ 2))) (by
      intro t _
      nlinarith [sq_nonneg (Real.sqrt (e t) - m), Real.sq_sqrt (hn t)])
  rw [integral_const_mul, integral_add hi intervalIntegrable_const, integral_const,
    sub_zero, one_smul] at h
  unfold m at h
  linarith

lemma variation (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1)) :
    HasDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..1, (f t + s • g t) ⬝ᵥ (f t + s • g t))
      (2 * ∫ t in (0 : ℝ)..1, f t ⬝ᵥ g t) 0 := by
  -- Identify the integral as a quadratic before taking its derivative.
  have h (s : ℝ) : (∫ t in (0 : ℝ)..1, (f t + s • g t) ⬝ᵥ (f t + s • g t)) =
      (∫ t in (0 : ℝ)..1, f t ⬝ᵥ f t) + 2 * s * (∫ t in (0 : ℝ)..1, f t ⬝ᵥ g t) +
      s ^ 2 * (∫ t in (0 : ℝ)..1, g t ⬝ᵥ g t) := by
    simp only [dot_expand]
    rw [integral_add ((dot_int hf hf).add ((dot_int hf hg).const_mul _))
        ((dot_int hg hg).const_mul _),
      integral_add (dot_int hf hf) ((dot_int hf hg).const_mul _),
      integral_const_mul, integral_const_mul]
  simp_rw [h]
  have hs := hasDerivAt_id' (0 : ℝ)
  simpa using ((hasDerivAt_const (0 : ℝ) (∫ t in (0 : ℝ)..1, f t ⬝ᵥ f t)).fun_add
    ((hs.const_mul 2).mul_const (∫ t in (0 : ℝ)..1, f t ⬝ᵥ g t))).fun_add
    ((hs.fun_pow 2).mul_const (∫ t in (0 : ℝ)..1, g t ⬝ᵥ g t))

lemma periodic_parts {df dg : ℝ → Fin n → ℝ}
    (hp : ∀ i, f 0 i = f 1 i ∧ g 0 i = g 1 i)
    (hd : ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (fun s => f s i) (df t i) t ∧ HasDerivAt (fun s => g s i) (dg t i) t)
    (hf : ContinuousOn f (Set.Icc 0 1)) (hdf : ContinuousOn df (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (hdg : ContinuousOn dg (Set.Icc 0 1)) :
    2 * ∫ t in (0 : ℝ)..1, f t ⬝ᵥ dg t = -2 * ∫ t in (0 : ℝ)..1, df t ⬝ᵥ g t := by
  have h := integral_eq_sub_of_hasDerivAt (f := fun t => f t ⬝ᵥ g t)
    (f' := fun t => df t ⬝ᵥ g t + f t ⬝ᵥ dg t) (by
      rw [Set.uIcc_of_le zero_le_one]
      exact fun t ht => dot_deriv fun i => hd i t ht)
    ((dot_int hdf hg).add (dot_int hf hdg))
  rw [integral_add (dot_int hdf hg) (dot_int hf hdg),
    show f 0 = f 1 from funext fun i => (hp i).1,
    show g 0 = g 1 from funext fun i => (hp i).2] at h
  linarith

end LoopEnergy

open LoopEnergy

theorem OMA.solution : type_of% @OMA.S_mo_24229.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n v hv
    exact length_sq_le (dot_cont hv hv) fun t =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg (v t i)
  · intro n g w hg hw
    exact variation hg hw
  · intro n f df g dg hp hd hf hdf hg hdg
    exact periodic_parts hp hd hf hdf hg hdg
  · intro n C v w hv hw h
    rw [← integral_const_mul]
    exact integral_mono_on zero_le_one (dot_int hw hw) ((dot_int hv hv).const_mul _) h
  · intro X Y Z EX EY EZ F G CF CG hCG _ _ hF hG x
    rw [mul_assoc]
    exact (hG (F x)).trans (mul_le_mul_of_nonneg_left (hF x) hCG)
