import OMAStatements.S_mo_467983

-- Problem: mo-467983
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_467983 Matrix

private lemma pairing_injective {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (h : IsMonodromyMat B) : Function.Injective B.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hn
  rw [mulVecLin_apply] at hv
  simpa [hv] using h.2 v hn

private lemma pairing_congr {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (P : Matrix.GeneralLinearGroup (Fin g) ℤ) (h : IsMonodromyMat B) :
    IsMonodromyMat (P.valᵀ * B * P.val) ∧ (P.valᵀ * B * P.val).det = B.det := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, h.1, Matrix.mul_assoc]
  · intro v hv
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    apply h.2
    intro he
    exact hv (mulVec_injective_of_isUnit P.isUnit (he.trans (mulVec_zero _).symm))
  · rw [det_mul, det_mul, det_transpose]
    rcases Int.isUnit_iff.mp ((isUnit_iff_isUnit_det _).mp P.isUnit) with hp | hp <;>
      simp [hp]

-- Reduce a surjective integral functional modulo n, then use the first isomorphism theorem.
private lemma cyclic_quotient {g n : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (f : (Fin g → ℤ) →ₗ[ℤ] ℤ) (hf : Function.Surjective f)
    (h : ∀ v, v ∈ LinearMap.range B.mulVecLin ↔ (n : ℤ) ∣ f v) :
    Nonempty (((Fin g → ℤ) ⧸ LinearMap.range B.mulVecLin) ≃ₗ[ℤ] ZMod n) := by
  let q := (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap.comp f
  have hq : Function.Surjective q := ZMod.intCast_surjective.comp hf
  have he : LinearMap.range B.mulVecLin = LinearMap.ker q := by
    ext v
    rw [h, LinearMap.mem_ker]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f v) n).symm
  rw [he]
  exact ⟨q.quotKerEquivOfSurjective hq⟩

private lemma tate_quotient (n : ℕ) :
    Nonempty (((Fin 1 → ℤ) ⧸ LinearMap.range (tateMat n).mulVecLin) ≃ₗ[ℤ] ZMod n) := by
  apply cyclic_quotient (tateMat n) (LinearMap.proj 0)
  · exact fun z => ⟨fun _ => z, rfl⟩
  intro v
  change (∃ w, (tateMat n).mulVecLin w = v) ↔ (n : ℤ) ∣ v 0
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w 0, by simp [tateMat, mulVec, dotProduct]⟩
  · rintro ⟨k, hk⟩
    refine ⟨fun _ => k, ?_⟩
    funext i
    fin_cases i
    simpa [tateMat, mulVec, dotProduct] using hk.symm

private lemma banana_quotient :
    Nonempty (((Fin 2 → ℤ) ⧸ LinearMap.range bananaMat.mulVecLin) ≃ₗ[ℤ] ZMod 3) := by
  apply cyclic_quotient bananaMat ((LinearMap.proj 0 : (Fin 2 → ℤ) →ₗ[ℤ] ℤ) - LinearMap.proj 1)
  · intro z
    exact ⟨![z, 0], sub_zero z⟩
  intro v
  change (∃ w, bananaMat.mulVecLin w = v) ↔ (3 : ℤ) ∣ v 0 - v 1
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w 0 - w 1, ?_⟩
    norm_num [bananaMat, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · rintro ⟨k, hk⟩
    -- When the coordinate difference is 3k, the inverse matrix gives integral entries.
    refine ⟨![v 0 - k, v 1 + k], ?_⟩
    funext i
    fin_cases i <;> norm_num [bananaMat, mulVec, dotProduct, Fin.sum_univ_two] <;> omega

private lemma tate_pairing (n : ℕ) (hn : 1 ≤ n) : IsMonodromyMat (tateMat n) := by
  refine ⟨rfl, ?_⟩
  intro v hv
  have h0 : v 0 ≠ 0 := by
    intro he
    apply hv
    funext i
    fin_cases i
    exact he
  simp [tateMat, mulVec, dotProduct]
  have hp : 0 < (n : ℤ) := by omega
  nlinarith [mul_pos hp (sq_pos_of_ne_zero h0)]

private lemma banana_pairing : IsMonodromyMat bananaMat := by
  constructor
  · ext i j
    simp [bananaMat, eq_comm]
  intro v hv
  have hp : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_cases h : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro he
        apply hv
        funext i
        fin_cases i
        · exact h
        · exact he
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  norm_num [bananaMat, mulVec, dotProduct, Fin.sum_univ_two]
  -- The pairing is the sum of the two coordinate squares and their squared difference.
  nlinarith [sq_nonneg (v 0 - v 1)]

theorem OMA.solution : type_of% @OMA.S_mo_467983.main := by
  refine ⟨?_, ?_, ?_, banana_pairing, ?_, banana_quotient⟩
  · intro g B h
    exact ⟨pairing_injective B h, (Submodule.ker_mkQ _).symm, Submodule.mkQ_surjective _⟩
  · intro g B P h
    exact pairing_congr B P h
  · intro n hn
    exact ⟨tate_pairing n hn, det_fin_one _, tate_quotient n⟩
  · norm_num [det_fin_two, bananaMat]
