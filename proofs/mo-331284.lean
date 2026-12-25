import OMAStatements.S_mo_331284

-- Problem: mo-331284
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_331284

private theorem form_odd (a b x y : ℤ) : F a b (-x) (-y) = -F a b x y := by
  unfold F
  ring

private theorem represented_abs {a b x y m : ℤ} (h : F a b x y = m) (hm : m ≠ 0) :
    m.natAbs ∈ posValues a b := by
  refine ⟨by omega, ?_⟩
  by_cases hpos : 0 < m
  · exact ⟨x, y, by rw [h]; omega⟩
  · exact ⟨-x, -y, by rw [form_odd, h]; omega⟩

private theorem delta_sq (a b : ℤ) :
    4 * delta a b = (2 * b - 3 * a) ^ 2 + 27 * a ^ 2 := by
  unfold delta
  ring

private theorem delta_pos_def (a b : ℤ) :
    0 ≤ delta a b ∧ (delta a b = 0 ↔ a = 0 ∧ b = 0) := by
  have hd := delta_sq a b
  have ha := sq_nonneg a
  have hb := sq_nonneg (2 * b - 3 * a)
  refine ⟨by linarith, ?_, ?_⟩
  · intro hz
    have h₁ : a = 0 := sq_eq_zero_iff.mp (by linarith)
    have h₂ : 2 * b - 3 * a = 0 := sq_eq_zero_iff.mp (by linarith)
    exact ⟨h₁, by omega⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [delta]

theorem OMA.solution : type_of% @OMA.S_mo_331284.main := by
  refine ⟨?_, ?_, ?_, delta_sq, delta_pos_def, form_odd, ?_, ?_⟩
  · intro a b
    unfold cubicDisc delta
    ring
  · intro a b x y
    simp only [rot3, F]
    ring
  · intro x y
    simp [rot3]
    <;> ring
  · intro a b ha
    exact represented_abs (x := 1) (y := 0) (by simp [F]) ha
  · intro a b h
    exact represented_abs (x := 1) (y := 1) (by unfold F; ring) h
