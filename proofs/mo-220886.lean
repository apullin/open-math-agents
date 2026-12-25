import OMAStatements.S_mo_220886

-- Problem: mo-220886
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_220886 Complex
open scoped ComplexConjugate

private lemma hopf_norm (z : ℂ × ℂ) :
    normSq3 (hopfMap z) = (normSq z.1 + normSq z.2) ^ 2 := by
  simp only [normSq3, hopfMap, normSq_apply, mul_re, mul_im, conj_re, conj_im]
  ring

private lemma hopf_unit (z : ℂ × ℂ) (t : ℂ) (ht : normSq t = 1) :
    hopfMap (t * z.1, t * z.2) = hopfMap z := by
  have h : t * z.1 * conj (t * z.2) = z.1 * conj z.2 := by
    rw [map_mul, mul_mul_mul_comm, mul_conj, ht, ofReal_one, one_mul]
  simp only [hopfMap, h, normSq_mul, ht, one_mul]

-- One row of the equality of the matrices of pairwise products.
private lemma phase_coord (a b c d : ℂ) (hs : normSq a + normSq d = 1)
    (hm : a * conj b = c * conj d) :
    c = (c * conj a + d * conj b) * a := by
  calc
    c = c * ((↑(normSq a + normSq d)) : ℂ) := by rw [hs, ofReal_one, mul_one]
    _ = c * (a * conj a) + d * (c * conj d) := by
      rw [ofReal_add, ← mul_conj, ← mul_conj]
      ring
    _ = _ := by rw [← hm]; ring

private lemma hopf_fiber (z w : ℂ × ℂ)
    (hz : normSq z.1 + normSq z.2 = 1) (hw : normSq w.1 + normSq w.2 = 1) :
    hopfMap z = hopfMap w ↔
      ∃ a : ℂ, normSq a = 1 ∧ w.1 = a * z.1 ∧ w.2 = a * z.2 := by
  constructor
  · intro h
    simp only [hopfMap, Prod.mk.injEq] at h
    obtain ⟨hr, hi, hd⟩ := h
    have hm : z.1 * conj z.2 = w.1 * conj w.2 := by
      exact Complex.ext (mul_left_cancel₀ two_ne_zero hr) (mul_left_cancel₀ two_ne_zero hi)
    have hm' : z.2 * conj z.1 = w.2 * conj w.1 := by
      simpa only [map_mul, starRingEnd_self_apply, mul_comm] using congrArg (starRingEnd ℂ) hm
    -- The same phase works on both axes, with no division by a coordinate.
    let a := w.1 * conj z.1 + w.2 * conj z.2
    have h₁ : w.1 = a * z.1 := phase_coord _ _ _ _ (by linarith) hm
    have h₂ : w.2 = a * z.2 := by
      unfold a
      rw [add_comm]
      exact phase_coord _ _ _ _ (by linarith) hm'
    refine ⟨a, ?_, h₁, h₂⟩
    rw [h₁, h₂, normSq_mul, normSq_mul, ← mul_add, hz, mul_one] at hw
    exact hw
  · rintro ⟨a, ha, h₁, h₂⟩
    exact (hopf_unit z a ha).symm.trans (congrArg hopfMap (Prod.ext h₁.symm h₂.symm))

private lemma hopf_lift (p : ℝ × ℝ × ℝ) (hp : normSq3 p = 1) :
    ∃ q : ℂ × ℂ, normSq q.1 + normSq q.2 = 1 ∧ hopfMap q = p := by
  obtain ⟨x, y, z⟩ := p
  change x ^ 2 + y ^ 2 + z ^ 2 = 1 at hp
  by_cases hz : z = 1
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    exact ⟨(1, 0), by simp, by simp [hopfMap, hx, hy, hz]⟩
  have hpos : 0 < (1 - z) / 2 := by
    have : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
    linarith [lt_of_le_of_ne this hz]
  let r := Real.sqrt ((1 - z) / 2)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r ^ 2 = (1 - z) / 2 := Real.sq_sqrt hpos.le
  let a : ℂ := ⟨x / (2 * r), y / (2 * r)⟩
  have ha : normSq a = (1 + z) / 2 := by
    simp only [a, normSq_mk]
    field_simp
    rw [hr2]
    linarith
  refine ⟨(a, ↑r), ?_, ?_⟩
  · simp only [ha, normSq_ofReal]
    linarith
  · simp only [hopfMap, ha, normSq_ofReal, conj_ofReal, mul_re, mul_im,
      ofReal_re, ofReal_im, mul_zero, sub_zero, zero_add, Prod.mk.injEq]
    refine ⟨?_, ?_, by linarith⟩ <;> unfold a <;> dsimp <;> field_simp

private lemma vectors (u v x : Fin 3 → ℝ) :
    cross3 u v + cross3 v u = 0 ∧
    cross3 u (cross3 v x) + cross3 v (cross3 x u) + cross3 x (cross3 u v) = 0 ∧
    dot3 (cross3 u v) (cross3 u v) + dot3 u v ^ 2 = dot3 u u * dot3 v v ∧
    dot3 u (cross3 v x) = dot3 v (cross3 x u) ∧
    dot3 v (cross3 x u) = dot3 x (cross3 u v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [cross3] <;> ring
  · funext i
    fin_cases i <;> simp [cross3] <;> ring
  all_goals simp [dot3, cross3] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_220886.main := by
  intro z w p u v x t
  exact ⟨hopf_norm z, hopf_unit z t, hopf_fiber z w, hopf_lift p, vectors u v x⟩
