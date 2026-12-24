import OMAStatements.S_mo_394092

-- Problem: mo-394092
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_394092
open Filter Topology

namespace DoubleExp

abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev Vec := Fin 3 → ℝ

-- A cubic jet with a continuous fourth-order remainder.
def Jet (f : ℝ → M) (a b c d : M) : Prop :=
  ∃ r : ℝ → M, Continuous r ∧ ∀ t : ℝ,
    f t = a + t • b + t^2 • c + t^3 • d + t^4 • r t

variable {f g : ℝ → M} {a b c d w x y z : M}

lemma Jet.mul (hf : Jet f a b c d) (hg : Jet g w x y z) :
    Jet (fun t => f t * g t) (a*w) (a*x + b*w)
      (a*y + b*x + c*w) (a*z + b*y + c*x + d*w) := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  have cg : Continuous g := by
    rw [funext hg]
    fun_prop
  refine ⟨fun t => r t * g t + a * s t + b * (z + t • s t) +
    c * (y + t • z + t^2 • s t) +
    d * (x + t • y + t^2 • z + t^3 • s t), by fun_prop, ?_⟩
  intro t
  simp only [hf, hg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

lemma Jet.add (hf : Jet f a b c d) (hg : Jet g w x y z) :
    Jet (fun t => f t + g t) (a+w) (b+x) (c+y) (d+z) := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  refine ⟨fun t => r t + s t, hr.add hs, fun t => ?_⟩
  simp only [hf, hg]
  module

lemma Jet.smul (k : ℝ) (hf : Jet f a b c d) :
    Jet (fun t => k • f t) (k • a) (k • b) (k • c) (k • d) := by
  obtain ⟨r, hr, hf⟩ := hf
  refine ⟨fun t => k • r t, by fun_prop, fun t => ?_⟩
  simp only [hf]
  module

lemma Jet.exp (hf : Jet f 0 b c d) :
    Jet (fun t => exp3 (f t)) 1 b
      (c + (1/2:ℝ) • (b*b))
      (d + (1/2:ℝ) • (b*c+c*b) + (1/6:ℝ) • (b*b*b)) := by
  have h : Jet (fun _ => 1) 1 0 0 0 := ⟨fun _ => 0, continuous_const, by simp⟩
  have h2 := hf.mul hf
  simpa only [exp3, mul_zero, zero_mul, add_zero, zero_add, smul_zero] using
    (((h.add hf).add (h2.smul (1/2))).add ((h2.mul hf).smul (1/6)))

lemma Jet.limit (hf : Jet f a b c d) (hg : Jet g a b c d) (i j : Fin 3) :
    Tendsto (fun t : ℝ => (f t i j - g t i j) / t^3) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  have h : Continuous (fun t : ℝ => t * (r t i j - s t i j)) := by fun_prop
  have h0 : Tendsto (fun t : ℝ => t * (r t i j - s t i j)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using h.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto
  apply h0.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [hf, hg, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma skew_cross (u v : Vec) :
    skew3 (cross u v) = skew3 u * skew3 v - skew3 v * skew3 u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, skew3, cross] <;> ring

lemma skew_add (u v : Vec) : skew3 (u + v) = skew3 u + skew3 v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew3, neg_add, add_comm]

lemma skew_smul (t : ℝ) (u : Vec) : skew3 (t • u) = t • skew3 u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew3]

lemma cross_smul (s t : ℝ) (u v : Vec) :
    cross (s • u) (t • v) = (s * t) • cross u v := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

-- The transport commutator cancels the quadratic cross term.
lemma product_exp (A B : M)
    (hf : Jet f 0 A 0 0)
    (hg : Jet g 0 B ((-1/2:ℝ) • (A*B - B*A))
      ((1/8:ℝ) • (A*(A*B - B*A) - (A*B - B*A)*A))) :
    Jet (fun t => exp3 (f t) * exp3 (g t)) 1 (A+B)
      ((1/2:ℝ) • ((A+B)*(A+B)))
      ((-1/24:ℝ) • ((B*A - A*B)*A - A*(B*A - A*B)) +
       (-1/12:ℝ) • ((B*A - A*B)*B - B*(B*A - A*B)) +
       (1/6:ℝ) • ((A+B)*(A+B)*(A+B))) := by
  have h := hf.exp.mul hg.exp
  simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, smul_zero] at h
  convert h using 1
  · exact add_comm _ _
  all_goals
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc] <;>
    module

lemma skew_sub (u v : Vec) : skew3 (u - v) = skew3 u - skew3 v := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    (skew_add u ((-1 : ℝ) • v)).trans (congrArg (skew3 u + ·) (skew_smul (-1) v))

lemma matrix_limit : ∀ (v u : Fin 3 → ℝ) (i j : Fin 3),
      let LHS (t : ℝ) :=
        exp3 (t • skew3 v) *
          exp3 (skew3 (t • u - (t ^ 2 / 2) • cross v u + (t ^ 3 / 8) • cross v (cross v u)))
      let RHS (t : ℝ) := exp3 (skew3 (gavrilov3 curvSO3 (t • v) (t • u)))
      Filter.Tendsto (fun t : ℝ => (LHS t i j - RHS t i j) / t ^ 3)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  intro v u i j
  dsimp only
  refine Jet.limit (product_exp (skew3 v) (skew3 u) ?_ ?_) ?_ i j
  · exact ⟨fun _ => 0, continuous_const, by simp⟩
  · refine ⟨fun _ => 0, continuous_const, fun t => ?_⟩
    simp only [skew_add, skew_sub, skew_smul, skew_cross, zero_add, smul_zero, add_zero]
    module
  · have h : Jet (fun t : ℝ => skew3 (gavrilov3 curvSO3 (t • v) (t • u)))
        0 (skew3 v + skew3 u) 0
        ((-1/24:ℝ) • skew3 (cross (cross u v) v) +
         (-1/12:ℝ) • skew3 (cross (cross u v) u)) := by
      refine ⟨fun _ => 0, continuous_const, fun t => ?_⟩
      simp only [gavrilov3, curvSO3, cross_smul, skew_add, skew_smul, zero_add, smul_zero, add_zero]
      module
    simpa only [skew_cross, mul_zero, zero_mul, zero_add, smul_zero, add_zero] using h.exp

lemma generic : ∀ (V : Type*) [AddCommGroup V] [Module ℝ V]
      (R : V → V → V → V) (dR : V → V → V → V → V),
      (∀ u v w, R v u w = -R u v w) →
      (∀ u v w, R (-u) v w = -R u v w) →
      (∀ u v w₁ w₂, R u v (w₁ + w₂) = R u v w₁ + R u v w₂) →
      (∀ u v, R u u v = 0) →
      (∀ u v, R u v 0 = 0) →
      (∀ v w, R 0 v w = 0) →
      (∀ w u v z, dR w v u z = -dR w u v z) →
      (∀ v u, gavrilov3 R v u - gavrilov3 R u v = (1 / 2 : ℝ) • R u v (u + v)) ∧
      (∀ v, gavrilov3 R v (-v) = 0 ∧ gavrilov3 R v 0 = v ∧ gavrilov3 R 0 v = v) ∧
      (∀ v u,
        gavrilov4 R dR v u - gavrilov4 R dR u v =
          (1 / 2 : ℝ) • R u v (u + v) +
          (1 / 6 : ℝ) • dR v u v v + (1 / 4 : ℝ) • dR u u v v +
          (1 / 4 : ℝ) • dR v u v u + (1 / 6 : ℝ) • dR u u v u) := by
  intro V _ _ R dR skew oddR addR diag _ zeroR skewD
  refine ⟨?_, ?_, ?_⟩
  · intro v u
    unfold gavrilov3
    rw [skew u v u, skew u v v, addR]
    module
  · intro v
    simp [gavrilov3, oddR, diag, zeroR, skew 0 v]
  · intro v u
    unfold gavrilov4 gavrilov3
    rw [skew u v u, skew u v v, addR, skewD u u v u, skewD v u v u,
      skewD u u v v, skewD v u v v]
    module

lemma curv : ∀ u v w z : Fin 3 → ℝ,
      curvSO3 v u w = -curvSO3 u v w ∧
      curvSO3 u v w + curvSO3 v w u + curvSO3 w u v = 0 ∧
      inner3 (curvSO3 u v w) z = -inner3 w (curvSO3 u v z) := by
  intro u v w z
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [curvSO3, cross] <;> ring
  · funext i
    fin_cases i <;> simp [curvSO3, cross] <;> ring
  · simp [inner3, curvSO3, cross]
    ring

lemma pt : ∀ v u : Fin 3 → ℝ,
      v + pt3 v u + (1 / 2 : ℝ) • cross v (u - (1 / 2 : ℝ) • cross v u) +
        (1 / 12 : ℝ) • cross v (cross v u) - (1 / 12 : ℝ) • cross u (cross v u) =
      gavrilov3 curvSO3 v u := by
  intro v u
  funext i
  fin_cases i <;> simp [pt3, gavrilov3, curvSO3, cross] <;> ring

lemma comm : ∀ x y : Fin 3 → ℝ,
      skew3 (cross x y) = skew3 x * skew3 y - skew3 y * skew3 x ∧
      (skew3 x).transpose = -skew3 x := by
  intro x y
  refine ⟨skew_cross x y, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew3]

lemma gap : ∀ v u : Fin 3 → ℝ,
      bch3 v u - bch3 u v = cross v u ∧
      (bch3 v u - bch3 u v) - (gavrilov3 curvSO3 v u - gavrilov3 curvSO3 u v) =
        cross v u - (1 / 2 : ℝ) • curvSO3 u v (u + v) := by
  intro v u
  have h : bch3 v u - bch3 u v = cross v u := by
    funext i
    fin_cases i <;> simp [bch3, cross] <;> ring
  refine ⟨h, ?_⟩
  rw [h]
  funext i
  fin_cases i <;> simp [gavrilov3, curvSO3, cross] <;> ring

end DoubleExp

theorem OMA.solution : type_of% @OMA.S_mo_394092.main := by
  exact ⟨DoubleExp.generic, DoubleExp.curv, DoubleExp.pt, DoubleExp.comm,
    DoubleExp.matrix_limit, DoubleExp.gap⟩
