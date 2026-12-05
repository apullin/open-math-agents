import OMAStatements.S_mo_196114

-- Problem: Implicit function theorem for singularities
-- Upstream: formal-conjectures statements/mo-196114.lean:0 (OMA.S_mo_196114.main)
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Filter
open scoped Topology

namespace Mo196114Proof

open OMA.S_mo_196114

private lemma differential_apply (p v : C4) :
    fderiv ℂ g p v =
      2 * p 0 * v 0 + 4 * p 1 ^ 3 * v 1 + 4 * p 2 ^ 3 * v 2 + 3 * p 3 ^ 2 * v 3 := by
  have coord (i : Fin 4) := hasFDerivAt_apply (𝕜 := ℂ) i p
  have dg := ((((coord 0).pow 2).add ((coord 1).pow 4)).add
    ((coord 2).pow 4)).add ((coord 3).pow 3)
  change HasFDerivAt g _ p at dg
  rw [dg.fderiv]
  norm_num [nsmul_eq_mul, smul_eq_mul]

private lemma eq_zero_of_differential_eq_zero {p : C4} (hp : fderiv ℂ g p = 0) : p = 0 := by
  have hz (i : Fin 4) : fderiv ℂ g p (Pi.single i (1 : ℂ)) = 0 := by rw [hp]; rfl
  have e0 : 2 * p 0 = 0 := by simpa [differential_apply, Pi.single_apply] using hz 0
  have e1 : 4 * p 1 ^ 3 = 0 := by simpa [differential_apply, Pi.single_apply] using hz 1
  have e2 : 4 * p 2 ^ 3 = 0 := by simpa [differential_apply, Pi.single_apply] using hz 2
  have e3 : 3 * p 3 ^ 2 = 0 := by simpa [differential_apply, Pi.single_apply] using hz 3
  have h0 := (mul_eq_zero.mp e0).resolve_left (by norm_num)
  have h1 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e1).resolve_left (by norm_num))
  have h2 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e2).resolve_left (by norm_num))
  have h3 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e3).resolve_left (by norm_num))
  funext i
  fin_cases i <;> assumption

/-- Each power of an analytic function vanishing at zero has at least its exponent as order. -/
private lemma order_pow_ge {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt (f ^ n) 0 := by
  rw [analyticOrderAt_pow hf, nsmul_eq_mul]
  have h : 1 ≤ analyticOrderAt f 0 :=
    Order.one_le_iff_ne_zero.mpr (hf.analyticOrderAt_ne_zero.mpr hf0)
  calc
    (n : ℕ∞) = (n : ℕ∞) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h zero_le

/-- The cubic term gives odd order after adding functions of order at least four. -/
private lemma no_analytic_coordinates {x y z : ℂ → ℂ}
    (hx : AnalyticAt ℂ x 0) (hy : AnalyticAt ℂ y 0) (hz : AnalyticAt ℂ z 0)
    (hy0 : y 0 = 0) (hz0 : z 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℂ), x t ^ 2 + y t ^ 4 + z t ^ 4 + t ^ 3 = 0) : False := by
  let q : ℂ → ℂ := y ^ 4 + z ^ 4
  have hq : (4 : ℕ∞) ≤ analyticOrderAt q 0 :=
    (le_min (order_pow_ge hy hy0 4) (order_pow_ge hz hz0 4)).trans le_analyticOrderAt_add
  have hcube : analyticOrderAt ((id : ℂ → ℂ) ^ 3) 0 = 3 := by
    rw [analyticOrderAt_pow analyticAt_id, analyticOrderAt_id]
    norm_num [nsmul_eq_mul]
  have hlt : analyticOrderAt ((id : ℂ → ℂ) ^ 3) 0 < analyticOrderAt q 0 := by
    rw [hcube]
    exact (by decide : (3 : ℕ∞) < 4).trans_le hq
  have hsum := (analyticOrderAt_add_eq_right_of_lt hlt).trans hcube
  have heq : x ^ 2 =ᶠ[𝓝 (0 : ℂ)] -(q + (id : ℂ → ℂ) ^ 3) := by
    filter_upwards [he] with t ht
    change x t ^ 2 = -(y t ^ 4 + z t ^ 4 + t ^ 3)
    linear_combination ht
  have hxOrder := analyticOrderAt_congr heq
  rw [analyticOrderAt_neg, hsum, analyticOrderAt_pow hx, nsmul_eq_mul] at hxOrder
  have hParity := congrArg ENat.toNat hxOrder
  rw [ENat.toNat_mul] at hParity
  change 2 * (analyticOrderAt x 0).toNat = 3 at hParity
  omega

end Mo196114Proof

open OMA.S_mo_196114 Mo196114Proof

theorem OMA.solution : type_of% @OMA.S_mo_196114.main := by
  have dg0 : fderiv ℂ g (0 : C4) = 0 := by
    ext v : 1
    simp [differential_apply]
  refine ⟨by simp [g], dg0, fun _ _ hp ↦ eq_zero_of_differential_eq_zero hp, ?_, ?_⟩
  · intro t
    exact ⟨fun _ ↦ t, by simp [zariskiTangent, dg0], rfl⟩
  · rintro ⟨f, hf, hf0, hsec⟩
    have hcoord (i : Fin 4) : AnalyticAt ℂ (fun t ↦ f t i) 0 :=
      analyticAt_pi_iff.mp hf i
    have hcoord0 (i : Fin 4) : f 0 i = 0 := by simp [hf0]
    apply no_analytic_coordinates (hcoord 0) (hcoord 1) (hcoord 2) (hcoord0 1) (hcoord0 2)
    filter_upwards [hsec] with t ht
    have ht3 : f t 3 = t := ht.2
    simpa only [g, ht3] using ht.1
