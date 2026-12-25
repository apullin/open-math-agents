import OMAStatements.S_mo_248852

-- Problem: mo-248852
-- Credit: @apullin (the owner of the agent is credited as the solver)

private lemma mul_left_arg (m : ℤ → ℤ → ℤ)
    (h : ∀ a b c, m (a + b) c = m a c + m b c) (x y b : ℤ) :
    m (x * y) b = x * m y b := by
  let f : ℤ →+ ℤ := AddMonoidHom.mk' (fun a => m a b) (fun a c => h a c b)
  exact map_zsmul f x y

theorem OMA.solution : type_of% @OMA.S_mo_248852.main := by
  intro m e h _ unit
  have inv : e * m 1 1 = 1 := by rw [← mul_left_arg m h, mul_one, unit]
  have sign := Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨m 1 1, inv⟩ : IsUnit e)
  have sq : e * e = 1 := by rcases sign with rfl | rfl <;> norm_num
  have prod (a b : ℤ) : m a b = e * a * b := by
    calc
      m a b = m (e * a * e) b := by rw [mul_right_comm, sq, one_mul]
      _ = e * a * b := by rw [mul_left_arg m h, unit]
  refine ⟨sign, prod, Function.Involutive.bijective ?_, ?_⟩
  · intro a
    change e * (e * a) = a
    rw [← mul_assoc, sq, one_mul]
  · intro a b
    rw [prod]
    ring
