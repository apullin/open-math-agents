import OMAStatements.S_mo_280442

-- Problem: mo-280442
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Real OMA.S_mo_280442

private lemma lift_shift {g : ℝ → ℝ} {p : ℝ} (hg : Function.Periodic g p)
    (c x : ℝ) (k : ℤ) :
    g (x + p * k) - c * (x + p * k) = g x - c * x - p * c * k := by
  rw [mul_comm p (k : ℝ), hg.int_mul k x]
  ring

private lemma deriv_period_of_shift {f : ℝ → ℝ} {p d : ℝ}
    (h : ∀ x, f (x + p) = f x - d) : Function.Periodic (deriv f) p := by
  intro x
  rw [← deriv_comp_add_const, funext h, deriv_sub_const]

private lemma sine_lift_deriv (c : ℝ) :
    deriv (fun x => sin x - c * x) = fun x => cos x - c := by
  funext x
  simpa only [mul_one] using
    ((Real.hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).const_mul c)).deriv

private lemma novikov_bound {a : ℤ → ℤ} (ha : IsNovikov a) :
    ∃ N : ℤ, ∀ k < N, a k = 0 := by
  obtain ⟨b, hb⟩ := (ha 0).bddBelow
  refine ⟨min b 0, ?_⟩
  intro k hk
  obtain ⟨hkb, hk0⟩ := lt_min_iff.mp hk
  by_contra h
  exact hkb.not_ge (hb (show k ∈ {i : ℤ | i ≤ 0 ∧ a i ≠ 0} from ⟨hk0.le, h⟩))

theorem OMA.solution : type_of% @OMA.S_mo_280442.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g c hc _ hg f
    have hs : ∀ (x : ℝ) (k : ℤ), f (x + 2 * π * k) = f x - 2 * π * c * k :=
      lift_shift (p := 2 * π) (g := g) hg c
    have hp : 0 < 2 * π * c := by positivity
    refine ⟨hs, ?_, ?_, ?_⟩
    · intro x B
      obtain ⟨k, hk⟩ := exists_int_gt ((f x - B) / (2 * π * c))
      refine ⟨k, ?_⟩
      rw [hs]
      linarith [(div_lt_iff₀ hp).mp hk]
    · intro x B
      obtain ⟨k, hk⟩ := exists_int_lt ((f x - B) / (2 * π * c))
      refine ⟨k, ?_⟩
      rw [hs]
      linarith [(lt_div_iff₀ hp).mp hk]
    · apply deriv_period_of_shift (d := 2 * π * c)
      intro x
      simpa only [Int.cast_one, mul_one] using hs x 1
  · intro c hc hc1 f k xp xm
    have hcos := Real.cos_arccos (show -1 ≤ c by linarith) hc1.le
    have hpos : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have hd : deriv f = fun x => cos x - c := sine_lift_deriv c
    have hdd : deriv (deriv f) = fun x => -sin x := by
      rw [hd]
      funext x
      rw [deriv_sub_const, (Real.hasDerivAt_cos x).deriv]
    simp [hdd, hd, xp, xm, mul_comm (2 * π) (k : ℝ), Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi, hcos, Real.sin_arccos, hpos]
  · intro c hc x
    rw [sine_lift_deriv]
    exact sub_neg.mpr ((Real.cos_le_one x).trans_lt hc)
  · intro f γ t hf hγ
    refine ⟨?_, neg_nonpos.mpr (sq_nonneg _), by simp⟩
    simpa only [Function.comp_def, mul_neg, pow_two] using hf.hasDerivAt.comp t hγ
  · intro a b m ha hb
    refine ⟨novikov_bound ha, ?_, ?_⟩
    · intro M
      apply ((ha M).union (hb M)).subset
      rintro k ⟨hk, h⟩
      by_cases hka : a k = 0
      · exact Or.inr ⟨hk, by simpa [hka] using h⟩
      · exact Or.inl ⟨hk, hka⟩
    · intro M
      apply ((ha (M - m)).image (fun i => i + m)).subset
      rintro k ⟨hk, h⟩
      exact ⟨k - m, ⟨sub_le_sub_right hk m, h⟩, sub_add_cancel k m⟩
