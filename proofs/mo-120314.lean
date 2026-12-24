import OMAStatements.S_mo_120314

-- Problem: mo-120314
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- The repeated-loop obstruction is due to Sergei Ivanov, comment on
-- https://mathoverflow.net/q/120314, as described in the problem statement.

open scoped Matrix Topology
open Real Filter intervalIntegral
noncomputable section
namespace ConeLoops

abbrev Pt := ℝ × ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def coords (p : Pt) : Fin 2 → ℝ := ![p.1, p.2]

def speed (m : Mat) (v : Pt) : ℝ :=
  √(coords v ⬝ᵥ m.mulVec (coords v))

def len (g : Pt → Mat) (γ : ℝ → Pt) :=
  ∫ t in (0 : ℝ)..2 * π, speed (g (γ t)) (deriv γ t)

lemma speed_smul (m : Mat) (v : Pt) (a : ℝ) :
    speed m (a • v) = |a| * speed m v := by
  have h : coords (a • v) = a • coords v := by
    funext i
    fin_cases i <;> rfl
  unfold speed
  rw [h, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

lemma cont_speed {X : Type} [TopologicalSpace X] {m : X → Mat} {v : X → Pt}
    (hm : Continuous m) (hv : Continuous v) : Continuous (fun x => speed (m x) (v x)) := by
  have h : Continuous (fun x => coords (v x)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hv.fst
    · exact hv.snd
  exact (h.dotProduct (hm.matrix_mulVec h)).sqrt

structure Motion where
  p : ℝ → Pt
  v : ℝ → Pt
  d : ∀ t, HasDerivAt p (v t) t
  cv : Continuous v
  pp : Function.Periodic p (2 * π)
  pv : Function.Periodic v (2 * π)

def unitDir (t : ℝ) : Pt := (cos t, sin t)

def circle : Motion where
  p := unitDir
  v t := (-sin t, cos t)
  d t := (hasDerivAt_cos t).prodMk (hasDerivAt_sin t)
  cv := by fun_prop
  pp t := by simp [unitDir]
  pv t := by simp

def radial (θ : ℝ) : Motion where
  p t := ((1 - cos t) / 2) • unitDir θ
  v t := (sin t / 2) • unitDir θ
  d t := by
    simpa using (((hasDerivAt_cos t).const_sub 1).div_const 2).smul_const (unitDir θ)
  cv := by fun_prop
  pp t := by simp
  pv t := by simp

def loop (u : Motion) (r : ℝ) (n : ℕ) (t : ℝ) : Pt :=
  r • u.p (n * t)

def profile (u : Motion) (g : Pt → Mat) (r t : ℝ) : ℝ :=
  speed (g (r • u.p t)) (u.v t)

def normalized (u : Motion) (g : Pt → Mat) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..2 * π, profile u g r t

variable (u : Motion) {g : Pt → Mat}

lemma cont_profile (hg : Continuous g) : Continuous (Function.uncurry (profile u g)) := by
  have hp : Continuous u.p := continuous_iff_continuousAt.mpr fun t => (u.d t).continuousAt
  exact cont_speed (hg.comp (continuous_fst.smul (hp.comp continuous_snd)))
    (u.cv.comp continuous_snd)

lemma cont_normalized (hg : Continuous g) : Continuous (normalized u g) :=
  continuous_parametric_intervalIntegral_of_continuous' (cont_profile u hg) _ _


lemma cont_slice (hg : Continuous g) (r : ℝ) : Continuous (profile u g r) :=
  (cont_profile u hg).comp (continuous_const.prodMk continuous_id)

lemma periods {f : ℝ → ℝ} {T : ℝ} (hf : Continuous f) (hp : Function.Periodic f T)
    (n : ℕ) : (∫ t in (0 : ℝ)..(n : ℝ) * T, f t) = n * ∫ t in (0 : ℝ)..T, f t := by
  simpa [zsmul_eq_mul] using hp.intervalIntegral_add_zsmul_eq (n : ℤ) 0
    (fun a b => hf.intervalIntegrable a b)

lemma length_formula (hg : Continuous g) (r : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    len g (loop u r n) = n * (|r| * normalized u g r) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hd (t : ℝ) : deriv (loop u r n) t = r • ((n : ℝ) • u.v (n * t)) := by
    have h : HasDerivAt (fun s : ℝ => (n : ℝ) * s) (n : ℝ) t := by
      simpa using (hasDerivAt_id' t).const_mul (n : ℝ)
    exact ((HasDerivAt.scomp t (u.d _) h).const_smul r).deriv
  have hp : Function.Periodic (profile u g r) (2 * π) := by
    intro t
    simp only [profile, u.pp t, u.pv t]
  have hc := cont_slice u hg r
  unfold len
  simp_rw [hd, speed_smul, abs_of_pos hn']
  change (∫ t in (0 : ℝ)..2 * π, |r| * ((n : ℝ) * profile u g r (n * t))) = _
  rw [integral_const_mul, integral_const_mul,
    integral_comp_mul_left _ hn'.ne', mul_zero, periods hc hp, smul_eq_mul,
    ← mul_assoc (n : ℝ), mul_inv_cancel₀ hn'.ne', one_mul]
  unfold normalized
  ring

lemma abs_sin_integral : (∫ t in (0 : ℝ)..2 * π, |sin t|) = 4 := by
  have hp : Function.Periodic (fun t => |sin t|) π := by
    intro t
    simp [sin_add_pi]
  have h : (∫ t in (0 : ℝ)..π, |sin t|) = 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..π, sin t := by
        apply integral_congr
        rw [Set.uIcc_of_le pi_pos.le]
        intro t ht
        exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
      _ = 2 := by simp [integral_sin]; norm_num
  have he := periods continuous_sin.abs hp 2
  norm_num [h] at he
  exact he

lemma radial_origin (g : Pt → Mat) (θ : ℝ) :
    normalized (radial θ) g 0 = 2 * speed (g 0) (unitDir θ) := by
  simp only [normalized, profile, zero_smul, radial, speed_smul, abs_div, abs_of_pos
    (show (0 : ℝ) < 2 by norm_num)]
  rw [integral_mul_const, integral_div, abs_sin_integral]
  ring

lemma circle_origin (hg : Continuous g) (c : ℝ)
    (h : ∀ θ, c ≤ speed (g 0) (unitDir θ)) :
    2 * π * c ≤ normalized circle g 0 := by
  have hc := cont_slice circle hg 0
  have hle : (fun _ : ℝ => c) ≤ profile circle g 0 := by
    intro t
    simpa [profile, circle, unitDir, sin_add_pi_div_two, cos_add_pi_div_two] using
      h (t + π / 2)
  have hh := integral_mono (show (0 : ℝ) ≤ 2 * π by positivity)
    (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _ (μ := MeasureTheory.volume)) hle
  simpa [normalized, integral_const, smul_eq_mul] using hh


def roundLen (g : Pt → Mat) (r : ℝ) (n : ℕ) :=
  len g (loop circle r n)

def rayLen (g : Pt → Mat) (r θ : ℝ) (n : ℕ) :=
  len g (fun t => (r * (1 - cos (n * t)) / 2 * cos θ,
    r * (1 - cos (n * t)) / 2 * sin θ))

lemma ray_formula (hg : Continuous g) (r θ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    rayLen g r θ n = n * (|r| * normalized (radial θ) g r) := by
  rw [← length_formula (radial θ) hg r n hn]
  unfold rayLen
  congr 1
  funext t
  ext <;> simp [loop, radial, unitDir] <;> ring

lemma scaling (g : Pt → Mat) (hg : Continuous g) (r θ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    roundLen g r n = n * roundLen g r 1 ∧ rayLen g r θ n = n * rayLen g r θ 1 := by
  unfold roundLen
  rw [length_formula circle hg r n hn, length_formula circle hg r 1 le_rfl,
    ray_formula hg r θ n hn, ray_formula hg r θ 1 le_rfl]
  simp

lemma compare_lengths (hg : Continuous g) (b c : ℝ)
    (hc : ∀ r : ℝ, 0 < r → r < 1 → roundLen g r 1 ≤ b * r)
    (hr : ∀ r θ : ℝ, 0 < r → r < 1 → c * (2 * r) ≤ rayLen g r θ 1) :
    2 * π * c ≤ b := by
  have ht (w : Motion) : Tendsto (normalized w g) (𝓝[>] 0) (𝓝 (normalized w g 0)) :=
    (cont_normalized w hg).continuousAt.mono_left nhdsWithin_le_nhds
  apply le_trans (circle_origin hg c _)
  · apply le_of_tendsto (ht circle)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r h
    have H := hc r h.1 h.2
    rw [roundLen, length_formula circle hg r 1 le_rfl, Nat.cast_one, one_mul,
      abs_of_pos h.1, mul_comm b] at H
    exact le_of_mul_le_mul_left H h.1
  · intro θ
    have H : 2 * c ≤ normalized (radial θ) g 0 := by
      apply ge_of_tendsto (ht (radial θ))
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r h
      have K := hr r θ h.1 h.2
      rw [ray_formula hg r θ 1 le_rfl, Nat.cast_one, one_mul, abs_of_pos h.1,
        show c * (2 * r) = r * (2 * c) by ring] at K
      exact le_of_mul_le_mul_left K h.1
    rw [radial_origin] at H
    linarith

lemma exact_of_bounded (f : ℕ → ℝ) (b δ : ℝ)
    (hs : ∀ n : ℕ, 1 ≤ n → f n = n * f 1)
    (hb : ∀ n : ℕ, 1 ≤ n → |f n - n * b| ≤ δ) :
    f 1 = b := by
  by_contra h
  have hd := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨m, hm⟩ := exists_nat_gt (δ / |f 1 - b|)
  have hn : 1 ≤ m + 1 := by omega
  have H := hb (m + 1) hn
  rw [hs _ hn, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at H
  exact (not_lt.mpr H) ((div_lt_iff₀ hd).mp (hm.trans (by push_cast; linarith)))

end ConeLoops

open ConeLoops

theorem OMA.solution : type_of% @OMA.S_mo_120314.main := by
  intro vec riemLen circleLoop radialLoop α hα hgap
  refine ⟨scaling, ?_, ?_⟩
  · rintro ⟨g, δ, hg, _, _, hc, hr⟩
    have bad : 2 * π * 1 ≤ α := by
      apply compare_lengths hg
      · intro r h₁ h₂
        apply le_of_eq
        apply exact_of_bounded (roundLen g r) (α * r) δ
          (fun n hn => (scaling g hg r 0 n hn).1)
        intro n hn
        rw [← mul_assoc]
        exact hc r h₁ h₂ n hn
      · intro r θ h₁ h₂
        rw [one_mul]
        apply ge_of_eq
        apply exact_of_bounded (rayLen g r θ) (2 * r) δ
          (fun n hn => (scaling g hg r θ n hn).2)
        intro n hn
        rw [← mul_assoc]
        exact hr r θ h₁ h₂ n hn
    linarith
  · rintro ε _ hε ⟨g, hg, _, hc, hr⟩
    have bad : 2 * π * (1 - ε) ≤ (1 + ε) * α := by
      apply compare_lengths hg
      · intro r h₁ h₂
        rw [mul_assoc]
        exact (hc r h₁ h₂).2
      · intro r θ h₁ h₂
        exact (hr r θ h₁ h₂).1
    have h := (lt_div_iff₀ (show 0 < 2 * π + α by positivity)).mp hε
    linarith

