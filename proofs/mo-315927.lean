import OMAStatements.S_mo_315927

-- Problem: mo-315927
-- Credit: @apullin

open OMA.S_mo_315927

namespace LinkingForm

variable {V : Type*} [Fintype V] [DecidableEq V]
  (dV : V → ℤ) (dE : V → V → ℤ)

theorem symmetric (hsym : ∀ v w, dE v w = dE w v) :
    (linkingMatrix dV dE).IsSymm := by
  ext v w
  by_cases h : v = w
  · subst w; rfl
  · simp [linkingMatrix, h, Ne.symm h, hsym w v]

theorem row (hdiag : ∀ v, dE v v = 0) (v : V) :
    ∑ w, linkingMatrix dV dE v w = dV v := by
  have entry (w : V) : linkingMatrix dV dE v w =
      (if v = w then framing dV dE v else 0) - dE v w := by
    by_cases h : v = w <;> simp [linkingMatrix, h, hdiag]
  simp [entry, Finset.sum_sub_distrib, framing]

theorem energy (hsym : ∀ v w, dE v w = dE w v) (hdiag : ∀ v, dE v v = 0)
    (x : V → ℝ) :
    2 * (∑ v, ∑ w, (linkingMatrix dV dE v w : ℝ) * x v * x w) =
      2 * (∑ v, (dV v : ℝ) * (x v) ^ 2) +
      ∑ v, ∑ w, (dE v w : ℝ) * (x v - x w) ^ 2 := by
  set A := linkingMatrix dV dE with hA
  have term (v w : V) :
      2 * ((A v w : ℝ) * x v * x w) =
        (A v w : ℝ) * x v ^ 2 + (A w v : ℝ) * x w ^ 2 +
        (dE v w : ℝ) * (x v - x w) ^ 2 := by
    rw [show A w v = A v w from (symmetric dV dE hsym).apply v w]
    by_cases h : v = w
    · subst w; ring
    · simp only [hA, linkingMatrix, if_neg h, Int.cast_neg]
      ring
  have rows : ∑ v, ∑ w, (A v w : ℝ) * x v ^ 2 = ∑ v, (dV v : ℝ) * x v ^ 2 := by
    simp only [← Finset.sum_mul, ← Int.cast_sum, hA, row dV dE hdiag]
  have cols : ∑ v, ∑ w, (A w v : ℝ) * x w ^ 2 = ∑ v, (dV v : ℝ) * x v ^ 2 :=
    Finset.sum_comm.trans rows
  simp only [Finset.mul_sum, term, Finset.sum_add_distrib]
  rw [rows, cols, ← two_mul, Finset.mul_sum]

theorem kernel_zero (hsym : ∀ v w, dE v w = dE w v) (hdiag : ∀ v, dE v v = 0)
    (hv : ∀ v, 0 < dV v) (he : ∀ v w, 0 ≤ dE v w)
    (x : V → ℝ) (hx : ∀ v, ∑ w, (linkingMatrix dV dE v w : ℝ) * x w = 0) :
    x = 0 := by
  have hz : ∑ v, ∑ w, (linkingMatrix dV dE v w : ℝ) * x v * x w = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    simp only [mul_right_comm _ (x v), ← Finset.sum_mul, hx v, zero_mul]
  funext v
  change x v = 0
  by_contra h
  have hp : 0 < ∑ i, (dV i : ℝ) * x i ^ 2 := by
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (Int.cast_nonneg (hv i).le) (sq_nonneg _)
    · exact ⟨v, Finset.mem_univ _, mul_pos (Int.cast_pos.mpr (hv v)) (sq_pos_of_ne_zero h)⟩
  have hn : 0 ≤ ∑ i, ∑ j, (dE i j : ℝ) * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (Int.cast_nonneg (he i j)) (sq_nonneg _)
  have eq := energy dV dE hsym hdiag x
  rw [hz, mul_zero] at eq
  exact (add_pos_of_pos_of_nonneg (mul_pos two_pos hp) hn).ne eq

end LinkingForm

theorem OMA.solution : type_of% @OMA.S_mo_315927.main := by
  intro V _ _ dV dE hsym hdiag
  exact ⟨LinkingForm.symmetric dV dE hsym, LinkingForm.row dV dE hdiag,
    LinkingForm.energy dV dE hsym hdiag, LinkingForm.kernel_zero dV dE hsym hdiag⟩
