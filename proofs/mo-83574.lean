import OMAStatements.S_mo_83574

-- Problem: mo-83574
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_83574
open Module

namespace Flag83574

theorem map_of_agree {V : Type*} [AddCommGroup V] [Module ℂ V] {P Q : Submodule ℂ V}
    (f : P ≃ₗ[ℂ] Q) (g : V ≃ₗ[ℂ] V) (h : ∀ x : P, (f x : V) = g x) :
    P.map g.toLinearMap = Q := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h ⟨y, hy⟩) ▸ (f ⟨y, hy⟩).property
  · intro hx
    obtain ⟨y, rfl'⟩ := f.surjective ⟨x, hx⟩
    exact ⟨y, y.property, (h y).symm.trans (congrArg Subtype.val rfl')⟩

-- Compare the two embeddings inside T, then extend between their ranges.
theorem extend_inside {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {P Q U T : Submodule ℂ V} (hp : P ≤ U) (hq : Q ≤ T)
    (f : P ≃ₗ[ℂ] Q) (e : U ≃ₗ[ℂ] T) :
    ∃ b : U ≃ₗ[ℂ] T, ∀ x : P, (f x : V) = (b (Submodule.inclusion hp x) : V) := by
  let i := LinearEquiv.ofInjective (e.toLinearMap.comp (Submodule.inclusion hp))
    (e.injective.comp (Submodule.inclusion_injective hp))
  let j := LinearEquiv.ofInjective (Submodule.inclusion hq) (Submodule.inclusion_injective hq)
  obtain ⟨a, ha⟩ := Submodule.exists_linearEquiv_restrict_eq (i.symm.trans (f.trans j))
  refine ⟨e.trans a, fun x => ?_⟩
  have hx := ha (i x)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at hx
  exact congrArg (fun y : T => (y : V)) hx

-- A nonzero scalar changes the determinant but preserves every subspace image.
theorem normalizeSL {n : ℕ} (hn : 1 ≤ n) (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) ℂ, ∀ P : Submodule ℂ (Fin n → ℂ),
      P.map g.1.mulVecLin = P.map e.toLinearMap := by
  have hd : LinearMap.det e.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det e).ne_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (LinearMap.det e.toLinearMap)⁻¹ hn
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.ne_of_gt hn)] at hc
    exact inv_ne_zero hd hc.symm
  refine ⟨⟨LinearMap.toMatrix' (c • e.toLinearMap), ?_⟩, ?_⟩
  · rw [LinearMap.det_toMatrix', LinearMap.det_smul, finrank_pi, Fintype.card_fin,
      hc, inv_mul_cancel₀ hd]
  · intro P
    change P.map (Matrix.toLin' (LinearMap.toMatrix' (c • e.toLinearMap))) = _
    rw [Matrix.toLin'_toMatrix', Submodule.map_smul _ _ c hc0]

theorem flag {n : ℕ} {P U Q T : Submodule ℂ (Fin n → ℂ)} (hn : 1 ≤ n)
    (hp : P ≤ U) (hq : Q ≤ T) (h₁ : finrank ℂ P = finrank ℂ Q)
    (h₂ : finrank ℂ U = finrank ℂ T) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) ℂ,
      P.map g.1.mulVecLin = Q ∧ U.map g.1.mulVecLin = T := by
  let f := LinearEquiv.ofFinrankEq P Q h₁
  obtain ⟨b, hb⟩ := extend_inside hp hq f (LinearEquiv.ofFinrankEq U T h₂)
  obtain ⟨a, ha⟩ := Submodule.exists_linearEquiv_restrict_eq b
  obtain ⟨g, hg⟩ := normalizeSL hn a
  refine ⟨g, (hg P).trans (map_of_agree f a ?_), (hg U).trans (map_of_agree b a ha)⟩
  exact fun x => (hb x).trans (ha (Submodule.inclusion hp x))

theorem pluckerLaws (u v : Fin 4 → ℂ) (a b c d : ℂ) :
    klein (plucker u v) = 0 ∧ plucker v u = -plucker u v ∧
      plucker (a • u + b • v) (c • u + d • v) = (a * d - b * c) • plucker u v := by
  refine ⟨?_, ?_, ?_⟩
  · simp [klein, plucker]
    ring
  · funext i
    fin_cases i <;> simp [plucker] <;> ring
  · funext i
    fin_cases i <;> simp [plucker] <;> ring

-- Expand along the first row and evaluate the four minors.
theorem pencil (u v w x : Fin 4 → ℂ) (s t : ℂ) :
    klein (s • plucker u v + t • plucker w x) =
      s * t * (Matrix.of ![u, v, w, x]).det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, klein, plucker,
    Matrix.submatrix_apply, Fin.succAbove]
  ring

end Flag83574

open Flag83574

theorem OMA.solution : type_of% @OMA.S_mo_83574.main := by
  refine ⟨?_, pluckerLaws, pencil, ?_, ?_⟩
  · intro n a b P U Q T hn hp hq hP hQ hU hT
    exact flag hn hp hq (hP.trans hQ.symm) (hU.trans hT.symm)
  · intro u v w x
    constructor
    · intro h
      simpa only [pencil, one_mul] using h 1 1
    · intro h s t
      rw [pencil, h, mul_zero]
  · intro w x y s t
    rw [pencil, Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl, mul_zero]
