import OMAStatements.S_mo_338975

-- Problem: mo-338975
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_338975

private theorem hesse_cusp {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (μ : K) :
    (∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      3 * (x ^ 2 - μ * y * z) = 0 ∧
      3 * (y ^ 2 - μ * x * z) = 0 ∧
      3 * (z ^ 2 - μ * x * y) = 0) ↔ μ ^ 3 = 1 := by
  simp only [mul_eq_zero_iff_left h3, sub_eq_zero]
  constructor
  · rintro ⟨x, y, z, hn, hx, hy, hz⟩
    have hp : (x * y * z) ^ 2 ≠ 0 := by
      apply pow_ne_zero
      simp only [ne_eq, mul_eq_zero]
      grind [sq_eq_zero_iff]
    apply mul_right_cancel₀ hp
    calc
      μ ^ 3 * (x * y * z) ^ 2 = (μ * y * z) * (μ * x * z) * (μ * x * y) := by ring
      _ = 1 * (x * y * z) ^ 2 := by rw [← hx, ← hy, ← hz]; ring
  · intro h
    refine ⟨1, 1, μ ^ 2, Or.inl one_ne_zero, ?_, ?_, ?_⟩
    · linear_combination -h
    · linear_combination -h
    · linear_combination μ * h

private theorem tau_involution {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (μ : K) (h : μ ≠ 1) : hesseTau (hesseTau μ) = μ := by
  have hd := sub_ne_zero.mpr h
  have ht : hesseTau μ - 1 = 3 / (μ - 1) := by
    unfold hesseTau
    field_simp
    ring
  rw [hesseTau, ht, hesseTau]
  field_simp
  ring

private theorem j_invariant {K : Type*} [Field K] (μ : K)
    (h : μ ≠ 1) (hu : μ ^ 3 ≠ 1) (ht : (hesseTau μ) ^ 3 ≠ 1) :
    hesseJ (hesseTau μ) = hesseJ μ := by
  have hd := sub_ne_zero.mpr h
  unfold hesseJ
  rw [div_eq_div_iff (pow_ne_zero 3 (sub_ne_zero.mpr ht))
    (pow_ne_zero 3 (sub_ne_zero.mpr hu))]
  unfold hesseTau
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_338975.main := by
  refine ⟨fun h3 μ => hesse_cusp h3 μ, ?_, fun h3 μ => tau_involution h3 μ,
    fun _ μ => j_invariant μ⟩
  intro t
  ring

