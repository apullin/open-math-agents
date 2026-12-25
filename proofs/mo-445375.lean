import OMAStatements.S_mo_445375

-- Problem: mo-445375
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem affine_deriv (u : ℝ → ℝ) (a b c x : ℝ)
    (hu : DifferentiableAt ℝ u ((x - b) / a)) :
    deriv (fun s => c * u ((s - b) / a)) x = c / a * deriv u ((x - b) / a) := by
  have h := ((hasDerivAt_id' x).sub_const b).div_const a
  exact ((hu.hasDerivAt.comp x h).const_mul c).deriv.trans (by ring)

open OMA.S_mo_445375

private theorem contact_frame (p : Fin 3 → ℝ) :
    (fun j : Fin 3 => deriv (fun s : ℝ => heisY (p + s • heisX p) j) 0 -
      deriv (fun s : ℝ => heisX (p + s • heisY p) j) 0) = ![0, 0, -1] ∧
    (Matrix.of ![heisX p, heisY p, ![0, 0, -1]]).det = -1 := by
  constructor
  · funext j
    fin_cases j <;> simp [heisX, heisY]
  · simp [Matrix.det_fin_three, heisX, heisY]

theorem OMA.solution : type_of% @OMA.S_mo_445375.main := by
  refine ⟨?_, ?_, ?_, contact_frame⟩
  · intro G J _ _ S
    refine ⟨{
      carrier := {g : G | (∀ s ∈ S, g • s ∈ S) ∧ (∀ s ∈ S, g⁻¹ • s ∈ S)}
      one_mem' := by simp
      mul_mem' := by
        intro g h hg hh
        constructor
        · intro s hs
          rw [mul_smul]
          exact hg.1 _ (hh.1 _ hs)
        · intro s hs
          rw [mul_inv_rev, mul_smul]
          exact hh.2 _ (hg.2 _ hs)
      inv_mem' := by
        intro g hg
        exact ⟨hg.2, by rw [inv_inv]; exact hg.1⟩
    }, fun _ => Iff.rfl⟩
  · intro u a b c x ha hu hdu ut
    have hc : ContinuousAt (fun s : ℝ => (s - b) / a) x := by fun_prop
    have h₁ : deriv ut =ᶠ[nhds x] fun s => c / a * deriv u ((s - b) / a) := by
      filter_upwards [hc.tendsto.eventually hu] with s hs
      exact affine_deriv u a b c s hs
    have h₂ : deriv (deriv ut) x = c / a ^ 2 * deriv (deriv u) ((x - b) / a) := by
      rw [h₁.deriv_eq, affine_deriv (deriv u) a b (c / a) x hdu]
      ring
    refine ⟨h₁.eq_of_nhds, h₂, ?_⟩
    intro hcn hne
    rw [h₂, h₁.eq_of_nhds]
    dsimp [ut]
    field_simp
  · intro x y z t a b c lam hx _ hz h
    constructor
    · rw [((hz.hasDerivAt.add_const c).fun_add (hx.hasDerivAt.const_mul b)).deriv,
        (hx.hasDerivAt.add_const a).deriv, h, add_mul]
    · rw [(hz.hasDerivAt.const_mul (lam ^ 2)).deriv, (hx.hasDerivAt.const_mul lam).deriv, h]
      ring
