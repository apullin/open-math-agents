import OMAStatements.S_mo_496060

-- Problem: mo-496060
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_496060
open Module
namespace Link496060
noncomputable section
variable {n : ℕ} (e : Fin n → ℕ) (z w v : Fin n → ℂ)

lemma polyDeriv :
    HasFDerivAt (fun x => (brieskornPoly n e x).re) (dReF n e z) z ∧
    HasFDerivAt (fun x => (brieskornPoly n e x).im) (dImF n e z) z := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) j z).pow (e j)
  constructor
  · convert! Complex.reCLM.hasFDerivAt.comp z h using 1
    ext v
    simp [dReF, grad1, ContinuousLinearMap.sum_apply, nsmul_eq_mul]
  · convert! Complex.imCLM.hasFDerivAt.comp z h using 1
    ext v
    simp [dImF, grad1, ContinuousLinearMap.sum_apply, nsmul_eq_mul]

lemma sphereDeriv : HasFDerivAt (unitSphereEq n) (dSphere n z) z := by
  have hr := fun j : Fin n => Complex.reCLM.hasFDerivAt.comp z (hasFDerivAt_apply j z)
  have hi := fun j : Fin n => Complex.imCLM.hasFDerivAt.comp z (hasFDerivAt_apply j z)
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hr j).fun_mul (hr j)).fun_add ((hi j).fun_mul (hi j))
  convert! h using 1
  ext v
  simp [dSphere, realInnerC, ContinuousLinearMap.sum_apply, Finset.mul_sum, two_mul, add_add_add_comm]

def pairing (n : ℕ) : (Fin n → ℂ) →ₗ[ℝ] Dual ℝ (Fin n → ℂ) where
  toFun x := (dHeight n x).toLinearMap
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change heightFn n (x + y) v = heightFn n x v + heightFn n y v
    simp [heightFn, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    apply LinearMap.ext
    intro v
    change heightFn n (r • x) v = r * heightFn n x v
    simp [heightFn, Complex.real_smul, mul_left_comm, ← Finset.mul_sum, mul_sub]

lemma pairing_inj : Function.Injective (pairing n) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  intro x hx
  funext j
  have h := DFunLike.congr_fun hx (Pi.single j (star (x j)))
  change heightFn n x _ = 0 at h
  simpa [heightFn, Pi.single_apply, Complex.star_def, mul_comm _ (x j), Complex.mul_conj] using h

lemma firstForm : pairing n (grad1 n e z) v = dReF n e z v := by
  change heightFn n (grad1 n e z) v = (∑ i, grad1 n e z i * v i).re
  simp only [heightFn, mul_comm (v _)]

lemma secondForm : pairing n (grad2 n e z) v = -(dImF n e z v) := by
  change heightFn n (grad2 n e z) v = -(∑ i, grad1 n e z i * v i).im
  simp only [heightFn, grad2, grad1, mul_comm (v _), mul_assoc Complex.I, ← Finset.mul_sum,
    Complex.I_mul_re]

lemma thirdForm : dSphere n z v = 2 * pairing n (grad3 n z) v := by
  change 2 * realInnerC n z v = 2 * heightFn n (grad3 n z) v
  simp [heightFn, realInnerC, grad3, Complex.star_def, Complex.re_sum, mul_comm]

def normals : Submodule ℝ (Fin n → ℂ) :=
  Submodule.span ℝ {grad1 n e z, grad2 n e z, grad3 n z}

-- The sign on the imaginary constraint and factor two on the sphere leave the kernel unchanged.
lemma tangent_eq :
    brieskornTangent n e z = ((normals e z).map (pairing n)).dualCoannihilator := by
  ext v
  simp only [brieskornTangent, Submodule.mem_inf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, Submodule.mem_dualCoannihilator]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩ φ ⟨x,hx,rfl⟩
    rw [thirdForm, mul_eq_zero] at h₃
    obtain ⟨a,b,c,rfl⟩ := Submodule.mem_span_triple.mp hx
    simp [firstForm, secondForm, h₁, h₂, h₃.resolve_left (by norm_num)]
  · intro h
    have h' : ∀ x ∈ normals e z, pairing n x v = 0 := fun x hx => h _ ⟨x,hx,rfl⟩
    have ha := h' (grad1 n e z) (Submodule.subset_span (by simp))
    have hb := h' (grad2 n e z) (Submodule.subset_span (by simp))
    have hc := h' (grad3 n z) (Submodule.subset_span (by simp))
    rw [firstForm] at ha
    rw [secondForm, neg_eq_zero] at hb
    exact ⟨⟨ha,hb⟩, by rw [thirdForm, hc, mul_zero]⟩

lemma critical :
    (∀ v ∈ brieskornTangent n e z, dHeight n w v = 0) ↔
      ∃ a b c : ℝ, w = a • grad1 n e z + b • grad2 n e z + c • grad3 n z := by
  change (∀ v ∈ brieskornTangent n e z, pairing n w v = 0) ↔ _
  rw [← Submodule.mem_dualAnnihilator, tangent_eq, Subspace.dualCoannihilator_dualAnnihilator_eq,
    Submodule.mem_map]
  simp only [pairing_inj.eq_iff, exists_eq_right, normals, Submodule.mem_span_triple]
  simp only [eq_comm]

lemma radial (x : ℂ) (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℂ) * x ^ (m - 1)) * (x / m) = x ^ m := by
  have h : (m : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  calc
    _ = x ^ (m - 1) * x := by field_simp
    _ = x ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]

lemma radialStar (x : ℂ) (m : ℕ) :
    star x * (x / m) = ((Complex.normSq x / (m : ℝ) : ℝ) : ℂ) := by
  rw [Complex.star_def, ← mul_div_assoc, mul_comm, Complex.mul_conj]
  push_cast
  rfl

lemma independent (he : ∀ j, 1 ≤ e j) (hz : z ∈ brieskornSet n e) :
    LinearIndependent ℝ ![grad1 n e z, grad2 n e z, grad3 n z] := by
  have hp : (∑ i, z i ^ e i) = 0 := hz.1
  have hs : (∑ i, Complex.normSq (z i)) = 1 := hz.2
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have hpos : 0 < ∑ i, Complex.normSq (z i) / (e i : ℝ) := by
    refine Finset.sum_pos' (fun i _ => div_nonneg (Complex.normSq_nonneg _) (by positivity))
      ⟨k, Finset.mem_univ _, div_pos (lt_of_le_of_ne (Complex.normSq_nonneg _) hk.symm) ?_⟩
    exact_mod_cast (show 0 < e k from he k)
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fin.sum_univ_three] at ha
  let b : ℂ := a 0 + (a 1 : ℂ) * Complex.I
  have rel (i : Fin n) : b * grad1 n e z i + (a 2 : ℂ) * star (z i) = 0 := by
    have h := congrFun ha i
    change a 0 • grad1 n e z i + a 1 • (Complex.I * grad1 n e z i) +
      a 2 • star (z i) = (0 : ℂ) at h
    simp only [Complex.real_smul] at h
    simpa only [b, add_mul, mul_assoc] using h
  -- Pair the relation with the weighted radial vector. The polynomial contribution sums to zero.
  have test (i : Fin n) :
      b * z i ^ e i + (a 2 : ℂ) * ((Complex.normSq (z i) / (e i : ℝ) : ℝ) : ℂ) = 0 := by
    have h := congrArg (fun t : ℂ => t * (z i / e i)) (rel i)
    simpa only [add_mul, mul_assoc b, mul_assoc (a 2 : ℂ), grad1,
      radial _ _ (he i), radialStar, zero_mul] using h
  have ht := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => test i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp, mul_zero, zero_add,
    ← Complex.ofReal_sum] at ht
  have hc : a 2 = 0 := by
    exact_mod_cast (mul_eq_zero.mp ht).resolve_right (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hg : grad1 n e z k ≠ 0 := by
    have hn : (e k : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (he k)
    exact mul_ne_zero hn (pow_ne_zero _ (Complex.normSq_pos.mp
      (lt_of_le_of_ne (Complex.normSq_nonneg _) hk.symm)))
  have hb : b = 0 := by
    have h := rel k
    rw [hc, Complex.ofReal_zero, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hg
  intro i
  fin_cases i
  · simpa [b] using congrArg Complex.re hb
  · simpa [b] using congrArg Complex.im hb
  · exact hc

lemma tangent_dim (h : LinearIndependent ℝ ![grad1 n e z, grad2 n e z, grad3 n z]) :
    finrank ℝ (brieskornTangent n e z) + 3 = 2 * n := by
  have hN : finrank ℝ (normals e z) = 3 := by
    have hr : Set.range ![grad1 n e z, grad2 n e z, grad3 n z] =
        {grad1 n e z, grad2 n e z, grad3 n z} := by
      rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]
    unfold normals
    rw [← hr, finrank_span_eq_card h, Fintype.card_fin]
  have hm := (Submodule.equivMapOfInjective (pairing n) pairing_inj (normals e z)).finrank_eq
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq ((normals e z).map (pairing n))
  rw [← hm, hN, ← tangent_eq, Module.finrank_pi_fintype] at hdim
  simpa [Complex.finrank_real_complex, add_comm, mul_comm] using hdim

lemma linkCompact : IsCompact (brieskornSet n e) := by
  have hp : Continuous (brieskornPoly n e) := by unfold brieskornPoly; fun_prop
  have hs : Continuous (unitSphereEq n) := by
    unfold unitSphereEq
    simp only [Complex.normSq_apply]
    fun_prop
  have hc : IsClosed (brieskornSet n e) :=
    (isClosed_eq hp continuous_const).inter (isClosed_eq hs continuous_const)
  apply (isCompact_closedBall (0 : Fin n → ℂ) 1).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have h : Complex.normSq (x j) ≤ 1 := calc
    _ ≤ unitSphereEq n x :=
      Finset.single_le_sum (f := fun i => Complex.normSq (x i))
        (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    _ = 1 := hx.2
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith

lemma sample :
    ![((1 + Complex.I) / 2 : ℂ), (1 - Complex.I) / 2, 0, 0, 0] ∈
      brieskornSet 5 ![2, 2, 2, 3, 5] := by
  constructor
  · norm_num [brieskornPoly, Fin.sum_univ_succ]
    ring_nf
    simp [Complex.I_sq]
  · norm_num [unitSphereEq, Fin.sum_univ_succ, Complex.normSq_apply, Complex.div_re,
      Complex.div_im]

end
end Link496060

open Link496060

theorem OMA.solution : type_of% @OMA.S_mo_496060.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n e z w _
    obtain ⟨hr, hi⟩ := polyDeriv e z
    exact ⟨hr, hi, sphereDeriv z, (dHeight n w).hasFDerivAt⟩
  · intro n e z he hz
    have h := independent e z he hz
    exact ⟨h, tangent_dim e z h⟩
  · intro n e z w _ _
    exact critical e z w
  · intro n e w
    have hc := linkCompact e
    refine ⟨hc, fun h => ?_⟩
    have hw : Continuous (heightFn n w) := (dHeight n w).continuous
    exact ⟨hc.exists_isMaxOn h hw.continuousOn, hc.exists_isMinOn h hw.continuousOn⟩
  · let e : Fin 5 → ℕ := ![2, 2, 2, 3, 5]
    let z : Fin 5 → ℂ := ![(1 + Complex.I) / 2, (1 - Complex.I) / 2, 0, 0, 0]
    have h := independent e z (by decide) sample
    refine ⟨z, sample, ?_, ?_, ?_⟩
    · have hd := tangent_dim e z h
      exact Nat.add_right_cancel (show finrank ℝ (brieskornTangent 5 e z) + 3 = 7 + 3 from hd)
    · refine ⟨![0, 0, 1, 0, 0], fun hw => ?_⟩
      obtain ⟨a,b,c,heq⟩ := (critical e z _).mp hw
      have he := congrFun heq 2
      change (1 : ℂ) = a • ((2 : ℂ) * 0 ^ 1) + b • (Complex.I * (2 * 0 ^ 1)) +
        c • star (0 : ℂ) at he
      simp at he
    · refine ⟨grad1 5 e z, h.ne_zero 0, (critical e z _).mpr ?_⟩
      exact ⟨1, 0, 0, by simp⟩

