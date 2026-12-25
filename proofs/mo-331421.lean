import OMAStatements.S_mo_331421

-- Problem: mo-331421
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_331421 Function

namespace SurfaceDiff

variable {A : Type*} [AddCommGroup A]

lemma iter_eq (k : ℕ) (f : ℕ → A) :
    iterDiff k f = (fwdDiff 1)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterDiff, ih, iterate_succ_apply']; rfl

lemma vanishes {k n : ℕ} {f : ℕ → A} (hf : (fwdDiff 1)^[k] f = 0) (h : k ≤ n) :
    (fwdDiff 1)^[n] f = 0 := by
  rw [← Nat.sub_add_cancel h, iterate_add_apply, hf]
  exact iterate_fixed (by ext; simp [fwdDiff]) _

lemma newton (d : ℕ) (f : ℕ → A) (hf : IsPolyDeg d f) (n : ℕ) :
    f n = ∑ j ∈ Finset.range (d + 1), (Nat.choose n j : ℤ) • iterDiff j f 0 := by
  rw [IsPolyDeg, iter_eq] at hf
  have h := shift_eq_sum_fwdDiff_iter 1 f n 0
  simp only [smul_eq_mul, mul_one, zero_add] at h
  refine h.trans (Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_)
  · intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [vanishes hf hj]
  · intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt hj]
  · intros
    simp [iter_eq]

-- Order zero means the sequence itself vanishes.
lemma product_zero {R : Type*} [CommRing R] {k l n : ℕ} {f g : ℕ → R}
    (hf : (fwdDiff 1)^[k] f = 0) (hg : (fwdDiff 1)^[l] g = 0)
    (h : k + l ≤ n + 1) : (fwdDiff 1)^[n] (f * g) = 0 := by
  induction n using Nat.strong_induction_on generalizing k l f g with
  | h n ih =>
    cases k with
    | zero =>
      change f = 0 at hf
      rw [hf, zero_mul]
      exact iterate_fixed (by ext; simp [fwdDiff]) _
    | succ k =>
      cases l with
      | zero =>
        change g = 0 at hg
        rw [hg, mul_zero]
        exact iterate_fixed (by ext; simp [fwdDiff]) _
      | succ l =>
        obtain _ | n := n
        · omega
        have rule : fwdDiff 1 (f * g) =
            fwdDiff 1 f * (fun r => g (r + 1)) + f * fwdDiff 1 g := by
          ext r
          simp only [fwdDiff, Pi.mul_apply, Pi.add_apply]
          ring
        have hs : (fwdDiff 1)^[l + 1] (fun r => g (r + 1)) = 0 := by
          ext r
          rw [fwdDiff_iter_comp_add, hg]
          rfl
        rw [iterate_succ_apply, rule, fwdDiff_iter_add]
        rw [iterate_succ_apply] at hg
        have hf' := hf
        rw [iterate_succ_apply] at hf'
        rw [ih n (by omega) hf' hs (by omega), ih n (by omega) hf hg (by omega), add_zero]

end SurfaceDiff

open SurfaceDiff

theorem OMA.solution : type_of% @OMA.S_mo_331421.main := by
  refine ⟨?_, newton, ?_, ?_⟩
  · intro A _ k n f
    simpa [iter_eq] using fwdDiff_iter_eq_sum_shift 1 f k n
  · intro R _ i j f g hf hg
    rw [IsPolyDeg, iter_eq] at hf hg ⊢
    exact product_zero (n := i + j + 1) hf hg (by omega)
  · intro H h₀ hs i
    cases i with
    | zero => exact h₀
    | succ i =>
      specialize hs i
      rw [IsPolyDeg, iter_eq] at hs ⊢
      exact hs
