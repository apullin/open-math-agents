import OMAStatements.S_mo_456313

-- Problem: mo-456313
-- Credit: @apullin (the owner of the agent is credited as the solver)

open scoped Matrix
open OMA.S_mo_456313

namespace Orbit456313

noncomputable def skew (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -z, x; z, 0, y; -x, -y, 0]

lemma skew_transpose (x y z : ℝ) : (skew x y z)ᵀ = -skew x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

lemma skew_norm (x y z : ℝ) : pairing (skew x y z) (skew x y z) = x^2 + y^2 + z^2 := by
  simp [pairing, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, skew]
  <;> ring

lemma skew_res (x y z : ℝ) : resSO2 (skew x y z) = z := by
  simp [resSO2, pairing, J3, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, skew]
  <;> ring

lemma skew_eq {X : Matrix (Fin 3) (Fin 3) ℝ} (h : Xᵀ = -X) :
    X = skew (X 0 2) (X 1 2) (X 1 0) := by
  have e (i j : Fin 3) : X j i = -X i j := congrFun (congrFun h i) j
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew] <;>
    linarith [e 0 0, e 1 1, e 2 2, e 1 0, e 0 2, e 1 2]

lemma skew_axis (a : ℝ) : a • J3 = skew 0 0 a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J3, skew]

lemma rotate {x y u v : ℝ} (h : x^2 + y^2 = u^2 + v^2) :
    ∃ c s : ℝ, c^2 + s^2 = 1 ∧ c*x - s*y = u ∧ s*x + c*y = v := by
  by_cases hd : x^2 + y^2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    have hu : u = 0 := by nlinarith [sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    exact ⟨1, 0, by simp [hx, hy, hu, hv]⟩
  refine ⟨(x*u + y*v)/(x^2+y^2), (x*v-y*u)/(x^2+y^2), ?_, ?_, ?_⟩
  · field_simp
    linear_combination -(x^2+y^2) * h
  · field_simp
    <;> ring
  · field_simp
    <;> ring

noncomputable def tilt (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, c, s; 0, -s, c]

lemma tilt_mem {c s : ℝ} (h : c^2 + s^2 = 1) :
    tilt c s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tilt, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith
  · simp [tilt, Matrix.det_fin_three]
    <;> nlinarith

lemma tilt_action (c s a : ℝ) :
    tilt c s * (a • J3) * (tilt c s)ᵀ = skew (s*a) 0 (c*a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tilt, J3, skew, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

noncomputable def spin (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; s, c]

lemma spin_mem {c s : ℝ} (h : c^2 + s^2 = 1) :
    spin c s ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  simpa [spin, Matrix.of_mem_specialOrthogonalGroup_fin_two_iff] using h

lemma emb_mem {c s : ℝ} (h : c^2 + s^2 = 1) :
    embSO2 (spin c s) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [embSO2, spin, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith
  · simp [embSO2, spin, Matrix.det_fin_three]
    <;> nlinarith

lemma spin_action {c s : ℝ} (h : c^2 + s^2 = 1) (x y z : ℝ) :
    embSO2 (spin c s) * skew x y z * (embSO2 (spin c s))ᵀ =
      skew (c*x-s*y) (s*x+c*y) z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embSO2, spin, skew, Matrix.mul_apply, Fin.sum_univ_three] <;>
    linarith [congrArg (fun t : ℝ => t*z) h]

lemma orbit_invariant {a : ℝ} {X : Matrix (Fin 3) (Fin 3) ℝ} (hx : X ∈ coadjOrbit a) :
    Xᵀ = -X ∧ pairing X X = a^2 := by
  obtain ⟨g, hg, rfl⟩ := hx
  have hg' := (Matrix.mem_orthogonalGroup_iff' _ _).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hg).1
  rw [skew_axis]
  constructor
  · simp [Matrix.transpose_mul, skew_transpose, Matrix.mul_assoc]
  · have inv (A : Matrix (Fin 3) (Fin 3) ℝ) :
        pairing (g * A * gᵀ) (g * A * gᵀ) = pairing A A := by
      unfold pairing
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (g * A), hg',
        Matrix.mul_one, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
        hg', Matrix.one_mul]
    simp [inv, skew_norm]

-- First tilt the axis into the meridian, then rotate along the parallel.
lemma skew_mem {x y z a : ℝ} (h : x^2 + y^2 + z^2 = a^2) :
    skew x y z ∈ coadjOrbit a := by
  let r := Real.sqrt (x^2 + y^2)
  have hr : r^2 = x^2 + y^2 := Real.sq_sqrt (by positivity)
  obtain ⟨c, s, hc, hz, hs⟩ := rotate (x := a) (y := 0) (u := z) (v := r) (by linarith)
  obtain ⟨d, t, hd, hx, hy⟩ := rotate (x := r) (y := 0) (u := x) (v := y) (by linarith)
  simp only [mul_zero, add_zero, sub_zero] at hz hs hx hy
  refine ⟨embSO2 (spin d t) * tilt c s,
    (Matrix.specialOrthogonalGroup _ _).mul_mem (emb_mem hd) (tilt_mem hc), ?_⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc _ (tilt c s),
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (tilt c s * _), tilt_action, hz, hs,
    spin_action hd]
  simp [hx, hy]

lemma sphere (a : ℝ) :
    coadjOrbit a = {X | Xᵀ = -X ∧ pairing X X = a^2} := by
  ext X
  refine ⟨orbit_invariant, ?_⟩
  rintro ⟨hs, hn⟩
  rw [skew_eq hs, skew_norm] at hn
  rw [skew_eq hs]
  exact skew_mem hn

lemma coordinates {a : ℝ} {X : Matrix (Fin 3) (Fin 3) ℝ} (hx : X ∈ coadjOrbit a) :
    ∃ x y z : ℝ, X = skew x y z ∧ x^2 + y^2 + z^2 = a^2 := by
  obtain ⟨hs, hn⟩ := orbit_invariant hx
  rw [skew_eq hs, skew_norm] at hn
  exact ⟨_, _, _, skew_eq hs, hn⟩

lemma fibre (a : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) (hx : X ∈ coadjOrbit a)
    (Y : Matrix (Fin 3) (Fin 3) ℝ) (hy : Y ∈ coadjOrbit a) (he : resSO2 X = resSO2 Y) :
    ∃ h ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, Y = embSO2 h * X * (embSO2 h)ᵀ := by
  obtain ⟨x, y, z, rfl, h⟩ := coordinates hx
  obtain ⟨u, v, w, rfl, k⟩ := coordinates hy
  rw [skew_res, skew_res] at he
  subst w
  obtain ⟨c, s, hc, hu, hv⟩ := rotate (x := x) (y := y) (u := u) (v := v) (by linarith)
  exact ⟨spin c s, spin_mem hc, by rw [spin_action hc, hu, hv]⟩

lemma projection (a : ℝ) (ha : 0 ≤ a) :
    resSO2 '' coadjOrbit a = Set.Icc (-a) a := by
  ext z
  rw [Set.mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg z) ha, sq_abs]
  constructor
  · rintro ⟨X, hx, rfl⟩
    obtain ⟨x, y, w, rfl, h⟩ := coordinates hx
    rw [skew_res]
    nlinarith [sq_nonneg x, sq_nonneg y]
  · intro hz
    refine ⟨skew (Real.sqrt (a^2 - z^2)) 0 z, skew_mem ?_, skew_res _ _ _⟩
    rw [Real.sq_sqrt (sub_nonneg.mpr hz)]
    ring

end Orbit456313

open Orbit456313

theorem OMA.solution : type_of% @OMA.S_mo_456313.main := by
  refine ⟨fun a _ => Orbit456313.sphere a, projection, ?_, fibre⟩
  intro a b
  rw [projection a (by positivity), Set.mem_Icc, ← abs_le]
  norm_cast
