import OMAStatements.S_mo_196114

-- Problem: Implicit function theorem for singularities
-- Upstream: formal-conjectures statements/mo-196114.lean:0
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Filter Topology
open OMA.S_mo_196114

private theorem g_fderiv_apply (p v : C4) :
    fderiv ℂ g p v =
      2 * p 0 * v 0 + 4 * p 1 ^ 3 * v 1 + 4 * p 2 ^ 3 * v 2 + 3 * p 3 ^ 2 * v 3 := by
  have D (i : Fin 4) := hasFDerivAt_apply (𝕜 := ℂ) i p
  have hd :=
    ((((D 0).pow 2).fun_add ((D 1).pow 4)).fun_add ((D 2).pow 4)).fun_add ((D 3).pow 3)
  unfold g
  rw [hd.fderiv]
  norm_num [smul_eq_mul]

private theorem no_section_germ {x y z : ℂ → ℂ}
    (hx : AnalyticAt ℂ x 0) (hy : AnalyticAt ℂ y 0) (hz : AnalyticAt ℂ z 0)
    (hy0 : y 0 = 0) (hz0 : z 0 = 0) :
    ¬ ((fun t => x t ^ 2 + y t ^ 4 + z t ^ 4 + t ^ 3) =ᶠ[𝓝 0] fun _ => 0) := by
  intro hzero
  have hquartic {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0) :
      (4 : ℕ∞) ≤ analyticOrderAt (u ^ 4) 0 := by
    have hp : (1 : ℕ∞) ≤ analyticOrderAt u 0 :=
      Order.one_le_iff_ne_zero.mpr (hu.analyticOrderAt_ne_zero.mpr hu0)
    rw [analyticOrderAt_pow hu]
    simpa using nsmul_le_nsmul_right hp 4
  have hquartics : (4 : ℕ∞) ≤ analyticOrderAt (y ^ 4 + z ^ 4) 0 :=
    (le_min (hquartic hy hy0) (hquartic hz hz0)).trans le_analyticOrderAt_add
  have hcubic : analyticOrderAt ((id : ℂ → ℂ) ^ 3) 0 = 3 := by
    simp [analyticOrderAt_pow analyticAt_id]
  -- The cubic has strictly smaller order than the quartic sum.
  have hord : analyticOrderAt (y ^ 4 + z ^ 4 + (id : ℂ → ℂ) ^ 3) 0 = 3 := by
    rw [analyticOrderAt_add_eq_right_of_lt, hcubic]
    rw [hcubic]
    exact lt_of_lt_of_le (by norm_num) hquartics
  have heq : x ^ 2 =ᶠ[𝓝 (0 : ℂ)] -(y ^ 4 + z ^ 4 + (id : ℂ → ℂ) ^ 3) := by
    filter_upwards [hzero] with t ht
    change x t ^ 2 = -(y t ^ 4 + z t ^ 4 + t ^ 3)
    linear_combination ht
  have hsquare := analyticOrderAt_congr heq
  rw [analyticOrderAt_pow hx, analyticOrderAt_neg, hord, nsmul_eq_mul] at hsquare
  have hnat : 2 * (analyticOrderAt x 0).toNat = 3 := by
    simpa only [ENat.toNat_mul, ENat.toNat_natCast, ENat.toNat_ofNat] using
      congrArg ENat.toNat hsquare
  omega

theorem OMA.solution : type_of% @OMA.S_mo_196114.main := by
  have hd : fderiv ℂ g 0 = 0 := by
    ext v
    simp [g_fderiv_apply]
  refine ⟨by simp [g], hd, ?_, ?_, ?_⟩
  · intro p _ hp
    funext i
    have hi := g_fderiv_apply p (Pi.single i (1 : ℂ))
    rw [hp, zero_apply] at hi
    fin_cases i <;> simpa [Pi.single_apply, mul_eq_zero] using hi.symm
  · intro t
    exact ⟨fun _ => t, by simp [zariskiTangent, hd], rfl⟩
  · rintro ⟨f, hf, hzero, hnear⟩
    have hc (i : Fin 4) : AnalyticAt ℂ (fun t => f t i) 0 :=
      ((ContinuousLinearMap.proj i : C4 →L[ℂ] ℂ).analyticAt (f 0)).comp hf
    have hz (i : Fin 4) : f 0 i = 0 := by rw [hzero]; rfl
    refine no_section_germ (hc 0) (hc 1) (hc 2) (hz 1) (hz 2) ?_
    filter_upwards [hnear] with t ht
    have hlast : f t 3 = t := ht.2
    simpa only [g, hlast] using ht.1
