import OMAStatements.S_mo_122655

-- Problem: mo-122655
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Polynomial OMA.S_mo_122655

namespace HilbP1

lemma hilb_add (P Q : Polynomial ℚ) (hp : IsHilbLike P) (hq : IsHilbLike Q)
    (hp0 : P ≠ 0) (hq0 : Q ≠ 0) :
    P + Q ≠ 0 ∧ (P + Q).natDegree = max P.natDegree Q.natDegree ∧ IsHilbLike (P + Q) := by
  have p : 0 < P.leadingCoeff := hp.resolve_left hp0
  have q : 0 < Q.leadingCoeff := hq.resolve_left hq0
  have h : 0 < (P + Q).coeff (max P.natDegree Q.natDegree) := by
    rw [coeff_add]
    rcases lt_trichotomy P.natDegree Q.natDegree with lt | eq | gt
    · rw [max_eq_right lt.le, coeff_eq_zero_of_natDegree_lt lt, zero_add]
      exact q
    · rw [max_eq_left eq.ge]
      exact add_pos p (by rw [eq]; exact q)
    · rw [max_eq_left gt.le, coeff_eq_zero_of_natDegree_lt gt, add_zero]
      exact p
  have d := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_add_le P Q) h.ne'
  refine ⟨?_, d, Or.inr ?_⟩
  · intro e
    simp [e] at h
  · rwa [leadingCoeff, d]

lemma line_sub (k : ℤ) (n : ℕ) :
    chLineP1 k - chLineP1 (k - (n : ℤ)) = (0, (n : ℤ)) ∧
    hilbLineP1 k - hilbLineP1 (k - (n : ℤ)) = C (n : ℚ) ∧
    (hilbLineP1 k - hilbLineP1 (k - (n : ℤ))).natDegree = 0 ∧
    (hilbLineP1 k).natDegree = 1 ∧ (hilbLineP1 (k - (n : ℤ))).natDegree = 1 := by
  have e : hilbLineP1 k - hilbLineP1 (k - (n : ℤ)) = C (n : ℚ) := by
    unfold hilbLineP1
    rw [add_sub_add_left_eq_sub, ← map_sub]
    simp
  refine ⟨?_, e, ?_, natDegree_X_add_C _, natDegree_X_add_C _⟩
  · simp [chLineP1, Prod.mk_sub_mk]
  · rw [e, natDegree_C]

end HilbP1

open HilbP1

theorem OMA.solution : type_of% @OMA.S_mo_122655.main := by
  refine ⟨fun _ _ _ => natDegree_add_le_of_degree_le, hilb_add, ?_, ?_, fun k n _ => line_sub k n⟩
  · intro P Q r hp hq hp0 hq0
    rw [(hilb_add P Q hp hq hp0 hq0).2.1, max_le_iff]
  · have h := line_sub 0 1
    norm_num only [Nat.cast_one, zero_sub] at h
    obtain ⟨ch, sub, d, d₀, d₁⟩ := h
    exact ⟨ch, sub, d, d₀, d₁, by simp [d, d₀, d₁]⟩
