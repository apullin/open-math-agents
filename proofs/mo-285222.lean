import OMAStatements.S_mo_285222

-- Problem: mo-285222
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Metric Set
open scoped ContDiff

namespace ChartEstimate

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma smoothJet (f : ℝ → E → F) (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) :
    ContDiff ℝ ∞ (fun z : ℝ × E => iteratedFDeriv ℝ n (f z.1) z.2) := by
  induction n with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp hf
  | succ n ih =>
    have h : ContDiff ℝ ∞ (Function.uncurry
        (fun z : ℝ × E => iteratedFDeriv ℝ n (f z.1))) :=
      ih.comp (show ContDiff ℝ ∞ (fun z : (ℝ × E) × E => (z.1.1, z.2)) by fun_prop)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm.contDiff.comp
      (h.fderiv (n := ∞) contDiff_snd (by simp))

lemma linearBound {K : Set E} (hK : IsCompact K) (f : ℝ × E → F)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ p, f (0, p) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ‖f (e, p)‖ ≤ C * e := by
  have hl := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).locallyLipschitz
  obtain ⟨C, hC⟩ := hl.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK)
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro e he p hp
  have h := hC.dist_le_mul (e, p) ⟨he, hp⟩ (0, p) ⟨left_mem_Icc.mpr zero_le_one, hp⟩
  simpa [hz, Prod.dist_eq, Real.norm_eq_abs, abs_of_nonneg he.1, he.1] using h

lemma jetBound {K : Set E} (hK : IsCompact K) (f : ℝ → E → F)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hz : ∀ p, f 0 p = 0) (n : ℕ) :
    ∃ C : ℝ, ∀ e ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ‖iteratedFDeriv ℝ n (f e) p‖ ≤ C * e := by
  have h0 : f 0 = fun _ => 0 := funext hz
  obtain ⟨C, _, hC⟩ := linearBound hK _ (smoothJet f hf n)
    (by simp [h0, iteratedFDeriv_fun_zero])
  exact ⟨C, hC⟩

-- Put the proposed lower bound and the radius in the same neighborhood of zero.
lemma lowerBound {K : Set E} (hK : IsCompact K) (f : ℝ × E → ℝ)
    (hf : Continuous f) (hp : ∀ p ∈ K, 0 < f (0, p)) :
    ∃ d : ℝ, 0 < d ∧ ∀ e ∈ Ioc (0 : ℝ) d, ∀ p ∈ K, d ≤ f (e, p) := by
  let U := {z : (ℝ × ℝ) × E | z.1.1 < f (z.1.2, z.2)}
  have ho : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have hs : {(0 : ℝ × ℝ)} ×ˢ K ⊆ U := by
    rintro ⟨u, p⟩ ⟨hu, h⟩
    change u = 0 at hu
    subst u
    exact hp p h
  obtain ⟨V, W, hV, _, hv, hw, h⟩ :=
    generalized_tube_lemma isCompact_singleton hK ho hs
  obtain ⟨d, hd, hdV⟩ := nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (hv (mem_singleton (0 : ℝ × ℝ))))
  refine ⟨d, hd, ?_⟩
  intro e he p hk
  have ht : (d, e) ∈ closedBall (0 : ℝ × ℝ) d := by
    simp [mem_closedBall, Prod.norm_def, Real.norm_eq_abs, abs_of_pos hd,
      abs_of_pos he.1, he.2]
  exact le_of_lt (show d < f (e, p) from h (a := ((d, e), p)) ⟨hdV ht, hw hk⟩)

lemma compareOnCompact {K : Set E} (hK : IsCompact K) (g h : ℝ × E → ℝ)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (heq : ∀ p, g (0, p) = h (0, p)) (hp : ∀ p ∈ K, 0 < h (0, p)) :
    ∃ C e0 : ℝ, 0 < e0 ∧ ∀ e ∈ Ioc (0 : ℝ) e0, ∀ p ∈ K,
      0 ≤ h (e, p) ∧ |g (e, p) - h (e, p)| ≤ C * e * h (e, p) := by
  obtain ⟨B, hB, hb⟩ := linearBound hK (g - h) (hg.sub hh) (by simp [heq])
  obtain ⟨d, hd, hl⟩ := lowerBound hK h hh.continuous hp
  refine ⟨B / d, min d 1, lt_min hd zero_lt_one, ?_⟩
  intro e he p hpk
  have hdp := hl e ⟨he.1, he.2.trans (min_le_left _ _)⟩ p hpk
  have he0 := he.1.le
  refine ⟨hd.le.trans hdp, ?_⟩
  calc
    _ ≤ B * e := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        hb e ⟨he0, he.2.trans (min_le_right _ _)⟩ p hpk
    _ = B / d * e * d := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hdp (by positivity)

lemma extendUnit (G H : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ)
    (h : ∀ v ∈ sphere (0 : E) 1, 0 ≤ H v v ∧ |G v v - H v v| ≤ c * H v v)
    (w : E) : 0 ≤ H w w ∧ |G w w - H w w| ≤ c * H w w := by
  by_cases hw : w = 0
  · simp [hw]
  let v := ‖w‖⁻¹ • w
  have hv : v ∈ sphere (0 : E) 1 := by
    simp [v, mem_sphere, norm_smul, hw]
  have he : ‖w‖ • v = w := smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w
  obtain ⟨hp, hb⟩ := h v hv
  rw [← he]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  constructor
  · positivity
  · rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_norm]
    simpa only [mul_left_comm, mul_assoc, mul_comm] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (norm_nonneg w)) (norm_nonneg w)

end ChartEstimate

open ChartEstimate

theorem OMA.solution : type_of% @OMA.S_mo_285222.main := by
  intro X Y _ _ _ _ _ _ G H hG hH hGH hpos R _hR
  constructor
  · exact jetBound (isCompact_closedBall (0 : X × Y) R)
      (fun e q => G (q.1, e • q.2) - H (q.1, e • q.2))
      (by unfold Function.uncurry; fun_prop)
      (by intro p; rw [zero_smul]; exact sub_eq_zero.mpr (hGH p.1))
  · let K := closedBall (0 : X) R ×ˢ sphere (0 : Y) 1 ×ˢ sphere (0 : X × Y) 1
    have hK : IsCompact K :=
      (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
    let g := fun z : ℝ × X × Y × (X × Y) =>
      G (z.2.1, z.1 • z.2.2.1) z.2.2.2 z.2.2.2
    let h := fun z : ℝ × X × Y × (X × Y) =>
      H (z.2.1, z.1 • z.2.2.1) z.2.2.2 z.2.2.2
    have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
    have hh : ContDiff ℝ ∞ h := by unfold h; fun_prop
    have hp : ∀ p ∈ K, 0 < h (0, p) := by
      rintro ⟨x, th, w⟩ ⟨_, _, hw⟩
      have hw0 : w ≠ 0 := by
        intro he
        simp [mem_sphere, he] at hw
      simpa [h] using hpos x w hw0
    obtain ⟨C, e0, he0, hc⟩ := compareOnCompact hK g h hg hh (by simp [g, h, hGH]) hp
    refine ⟨C, e0, he0, ?_⟩
    intro e he x hx th ht a b
    exact extendUnit (G (x, e • th)) (H (x, e • th)) (C * e)
      (fun v hv => hc e he (x, th, v) ⟨hx, ht, hv⟩) (a, e • b)
