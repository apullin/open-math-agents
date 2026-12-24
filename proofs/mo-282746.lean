import OMAStatements.S_mo_282746

-- Problem: mo-282746
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_282746

namespace FormCalc

variable {n : ℕ}

lemma commutator (f : (Fin n → ℝ) → ℝ) (ω : (Fin n → ℝ) → Form n)
    (x : Fin n → ℝ) (S : Finset (Fin n))
    (hf : DifferentiableAt ℝ f x)
    (hw : ∀ T, DifferentiableAt ℝ (fun y => ω y T) x) :
    hodgeDirac (mulForm f ω) x S - f x * hodgeDirac ω x S =
      clifford (grad f x) (ω x) S := by
  unfold hodgeDirac OMA.S_mo_282746.extDeriv codiff mulForm clifford wedgeV iotaV grad
  simp only [← sub_eq_add_neg, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;>
    simp [wedge, iota, hi, fderiv_fun_mul hf (hw _)] <;> ring

-- Each coordinate acts by a signed permutation of the basis.
def toggle (i : Fin n) (S : Finset (Fin n)) :=
  if i ∈ S then S.erase i else insert i S

def coeff (i : Fin n) (S : Finset (Fin n)) : ℝ :=
  if i ∈ S then formSign i S else -formSign i S

lemma mem_toggle (i j : Fin n) (S : Finset (Fin n)) :
    j ∈ toggle i S ↔ if j = i then j ∉ S else j ∈ S := by
  by_cases h : j = i
  · subst j
    by_cases hi : i ∈ S <;> simp [toggle, hi]
  · by_cases hi : i ∈ S <;> simp [toggle, hi, h]

lemma twice (i : Fin n) (S : Finset (Fin n)) : toggle i (toggle i S) = S := by
  ext k
  simp only [mem_toggle]
  split <;> simp

lemma commute (i j : Fin n) (S : Finset (Fin n)) :
    toggle i (toggle j S) = toggle j (toggle i S) := by
  ext k
  simp only [mem_toggle]
  split_ifs <;> simp

lemma sign_insert (i j : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) :
    formSign j (insert i S) = if i < j then -formSign j S else formSign j S := by
  unfold formSign
  rw [Finset.filter_insert]
  by_cases h : i < j
  · have hn : i ∉ S.filter (· < j) := by simp [hi]
    simp [h, Finset.card_insert_of_notMem hn, pow_succ]
  · simp [h]

lemma sign_toggle (i j : Fin n) (S : Finset (Fin n)) :
    formSign j (toggle i S) = if i < j then -formSign j S else formSign j S := by
  unfold toggle
  split
  next h =>
    have he := sign_insert i j (S.erase i) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase h] at he
    rw [he]
    split <;> simp
  next h => exact sign_insert i j S h

lemma coeff_self (i : Fin n) (S : Finset (Fin n)) :
    coeff i (toggle i S) = -coeff i S := by
  by_cases h : i ∈ S <;> simp [coeff, mem_toggle, sign_toggle, h]

lemma coeff_sq (i : Fin n) (S : Finset (Fin n)) : coeff i S ^ 2 = 1 := by
  have h : formSign i S ^ 2 = 1 := by
    unfold formSign
    rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
  unfold coeff
  split <;> simp [h]

lemma coeff_other {i j : Fin n} (h : i ≠ j) (S : Finset (Fin n)) :
    coeff j (toggle i S) = if i < j then -coeff j S else coeff j S := by
  by_cases hj : j ∈ S <;> by_cases hl : i < j <;>
    simp [coeff, mem_toggle, h.symm, sign_toggle, hj, hl]

lemma expand (v : Fin n → ℝ) (w : Form n) (S : Finset (Fin n)) :
    clifford v w S = ∑ i, v i * coeff i S * w (toggle i S) := by
  unfold clifford wedgeV iotaV
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [wedge, iota, coeff, toggle, h, mul_assoc]

lemma skew (v : Fin n → ℝ) (a b : Form n) :
    formInner (clifford v a) b = -formInner a (clifford v b) := by
  simp only [formInner, expand, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (γ := Finset (Fin n)), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  let e : Equiv.Perm (Finset (Fin n)) := ⟨toggle i, toggle i, twice i, twice i⟩
  apply Fintype.sum_equiv e
  intro S
  change _ = -(a (toggle i S) * (v i * coeff i (toggle i S) * b (toggle i (toggle i S))))
  rw [coeff_self, twice]
  ring

-- Symmetrizing the double sum cancels the terms with distinct indices.
lemma pair (v : Fin n → ℝ) (w : Form n) (S : Finset (Fin n)) (i j : Fin n) :
    v i * coeff i S * (v j * coeff j (toggle i S) * w (toggle j (toggle i S))) +
    v j * coeff j S * (v i * coeff i (toggle j S) * w (toggle i (toggle j S))) =
      if i = j then -2 * (v i ^ 2 * w S) else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, coeff_self, twice]
    linear_combination -2 * v i ^ 2 * w S * coeff_sq i S
  · rw [if_neg h, commute j i, coeff_other h, coeff_other (Ne.symm h)]
    rcases lt_or_gt_of_ne h with hl | hl
    · rw [if_pos hl, if_neg (not_lt_of_ge hl.le)]
      ring
    · rw [if_neg (not_lt_of_ge hl.le), if_pos hl]
      ring

lemma square (v : Fin n → ℝ) (w : Form n) (S : Finset (Fin n)) :
    clifford v (clifford v w) S = -(∑ i, v i ^ 2) * w S := by
  let F := fun i j => v i * coeff i S *
    (v j * coeff j (toggle i S) * w (toggle j (toggle i S)))
  have h : (∑ i, ∑ j, (F i j + F j i)) = -2 * ((∑ i, v i ^ 2) * w S) := by
    simp only [F, pair, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j => F j i)] at h
  simp only [expand, Finset.mul_sum]
  change (∑ i, ∑ j, F i j) = _
  linarith

lemma norm_identity (v : Fin n → ℝ) (w : Form n) :
    formInner (clifford v w) (clifford v w) = (∑ i, v i ^ 2) * formInner w w := by
  rw [skew]
  unfold formInner
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [square]
  ring

end FormCalc

theorem OMA.solution : type_of% @OMA.S_mo_282746.main := by
  intro n
  refine ⟨FormCalc.commutator, FormCalc.skew, FormCalc.square, FormCalc.norm_identity, ?_⟩
  intro f ω x M hf hw hM
  have he : (fun S => hodgeDirac (mulForm f ω) x S - f x * hodgeDirac ω x S) =
      clifford (grad f x) (ω x) :=
    funext fun S => FormCalc.commutator f ω x S hf hw
  rw [he, FormCalc.norm_identity]
  exact mul_le_mul_of_nonneg_right hM
    (Finset.sum_nonneg fun S _ => mul_self_nonneg (ω x S))

