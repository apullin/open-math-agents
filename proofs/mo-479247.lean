import OMAStatements.S_mo_479247

-- Problem: mo-479247
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_479247

lemma small {t : ℤ} (h : t^2 ≤ 3) : -1 ≤ t ∧ t ≤ 1 := by
  constructor <;> by_contra! ht
  · have : t ≤ -2 := by omega
    nlinarith
  · have : 2 ≤ t := by omega
    nlinarith

-- The orthogonality equation converts the indefinite norm into a sum of squares.
lemma bound {a b c d : ℤ} (h : a*a-b*b-c*c-d*d = -2)
    (e : 3*a+b+c+d=0) : a^2 ≤ 1 := by
  have f : 2*a^2+(a+b)^2+(a+c)^2+(a+d)^2=2 := by
    linear_combination -h + 2*a*e
  nlinarith [sq_nonneg (a+b), sq_nonneg (a+c), sq_nonneg (a+d)]

lemma getRoots : orthRoots = (explicitRoots : Set (Fin 4 → ℤ)) := by
  ext v
  constructor
  · intro h
    simp [orthRoots, intForm, antiK] at h
    have h₀ := bound h.1 h.2
    have ha := small (t := v 0) (by omega)
    have hb := small (t := v 1) (by nlinarith [h.1])
    have hc := small (t := v 2) (by nlinarith [h.1])
    have hd := small (t := v 3) (by nlinarith [h.1])
    simp [explicitRoots, funext_iff, Fin.forall_fin_succ]
    have hn : ¬(v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0) := by
      rintro ⟨e,f,g,i⟩
      simp [e,f,g,i] at h
    have he := h.2
    clear h h₀
    rcases lt_trichotomy (v 0) 0 with h | h | h
    · right; left; omega
    · right; right; omega
    · left; omega
  · simp only [Finset.mem_coe, explicitRoots, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      (simp only [orthRoots, Set.mem_setOf_eq]; decide)

lemma mem_sys (c : Fin 10 → ℂ) :
    c ∈ cubicSys ↔ c 0 = 0 ∧ c 3 = 0 ∧ c 2 = -c 1 := by
  change evalCubic c 1 0 0 = 0 ∧ evalCubic c 0 1 0 = 0 ∧ evalCubic c 1 1 0 = 0 ↔ _
  simp [evalCubic, and_congr_right_iff]
  intro h₀ h₃
  rw [h₀, h₃, zero_add, add_zero, add_eq_zero_iff_neg_eq, eq_comm]

-- The free coefficients are those of x²y and the six terms divisible by z.
lemma cubic_dim : Module.finrank ℂ cubicSys = 7 := by
  let e : cubicSys ≃ₗ[ℂ] (Fin 7 → ℂ) :=
    { toFun := fun c => ![c.val 1, c.val 4, c.val 5, c.val 6, c.val 7, c.val 8, c.val 9]
      invFun := fun u => ⟨![0, u 0, -u 0, 0, u 1, u 2, u 3, u 4, u 5, u 6],
        (mem_sys _).2 ⟨rfl, rfl, rfl⟩⟩
      left_inv := by
        intro c
        obtain ⟨h₀, h₃, h₂⟩ := (mem_sys _).1 c.property
        apply Subtype.ext
        funext i
        fin_cases i <;> first | rfl | exact h₀.symm | exact h₃.symm | exact h₂.symm
      right_inv := by
        intro u
        funext i
        fin_cases i <;> rfl
      map_add' := by
        intro c d
        funext i
        fin_cases i <;> rfl
      map_smul' := by
        intro r c
        funext i
        fin_cases i <;> rfl }
  exact e.finrank_eq.trans (Module.finrank_fin_fun ℂ)

-- Two members suffice to cut out the common zeros: z³ and xy(x-y).
lemma base (x y z : ℂ) : (∀ c ∈ cubicSys, evalCubic c x y z = 0) ↔
    (y = 0 ∧ z = 0) ∨ (x = 0 ∧ z = 0) ∨ (x = y ∧ z = 0) := by
  constructor
  · intro h
    have hz := h ![0,0,0,0,0,0,0,0,0,1] (by simp [mem_sys])
    have ht := h ![0,1,-1,0,0,0,0,0,0,0] (by simp [mem_sys])
    simp [evalCubic] at hz ht
    have hxy : x * y * (x-y) = 0 := by linear_combination ht
    simp only [mul_eq_zero, sub_eq_zero] at hxy
    tauto
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) c hc <;>
      obtain ⟨h₀, h₃, h₂⟩ := (mem_sys c).1 hc <;>
      simp [evalCubic, h₀, h₃, h₂] <;> ring

-- Use z(x²-xy+y²) in the transverse direction and xy(x-y) along the line.
lemma directions (a b : ℂ) (h : (a, b) ≠ (0, 0)) :
    (∃ c ∈ cubicSys, c 1 * a + c 4 * b ≠ 0) ∧
    (∃ c ∈ cubicSys, c 2 * a + c 6 * b ≠ 0) ∧
    (∃ c ∈ cubicSys, (c 1 + 2 * c 2 + 3 * c 3) * a + (c 4 + c 5 + c 6) * b ≠ 0) := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => h (Prod.ext ha hb)
    let c : Fin 10 → ℂ := ![0,0,0,0,1,-1,1,0,0,0]
    have hc : c ∈ cubicSys := by simp [c, mem_sys]
    refine ⟨⟨c, hc, ?_⟩, ⟨c, hc, ?_⟩, ⟨c, hc, ?_⟩⟩ <;> simp [c, hb]
  · let c : Fin 10 → ℂ := ![0,1,-1,0,0,0,0,0,0,0]
    have hc : c ∈ cubicSys := by simp [c, mem_sys]
    refine ⟨⟨c, hc, ?_⟩, ⟨c, hc, ?_⟩, ⟨c, hc, ?_⟩⟩ <;> simp [c, ha] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_479247.main := by
  refine ⟨?_, ?_, ⟨getRoots, by decide⟩, ⟨?_, ?_⟩, cubic_dim, base, directions⟩
  · rintro g rfl
    norm_num
  · refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, ?_⟩
    · simp [intMat, Matrix.det_diagonal, Fin.prod_univ_succ]
    · intro d
      rw [show (d : ℤ) * (d - 1) * 6 = 3 * d * (d - 1) * 2 by ring,
        Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  · intro d m₁ m₂ m₃ _ _ _ _ h
    simp [intForm, antiK, lineClass] at h ⊢
    omega
  · intro k
    simp [intForm, antiK, lineClass]
    ring
