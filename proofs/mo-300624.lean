import OMAStatements.S_mo_300624

-- Problem: mo-300624
-- Credit: @apullin

namespace WeightedTrace

variable {ι : Type} [Fintype ι] (m : ι → ℕ)

lemma exp_prod_iff (x : ι → ℝ) :
    (∏ w, Real.exp (x w) ^ m w) = 1 ↔ (∑ w, (m w : ℝ) * x w) = 0 := by
  rw [← Real.exp_eq_one_iff, Real.exp_sum]
  simp only [Real.exp_nat_mul]

lemma kernel_dim [Nonempty ι] (hm : ∀ w, 0 < m w) :
    Module.finrank ℝ (LinearMap.ker (dotProductBilin ℝ ℝ (fun w => (m w : ℝ)))) + 1 =
      Fintype.card ι := by
  let f : Module.Dual ℝ (ι → ℝ) := dotProductBilin ℝ ℝ (fun w => (m w : ℝ))
  have h : 0 < f (fun _ => 1) := by
    change 0 < ∑ w, (m w : ℝ) * 1
    exact Finset.sum_pos (fun w _ => mul_pos (Nat.cast_pos.mpr (hm w)) one_pos)
      Finset.univ_nonempty
  have hf : f ≠ 0 := fun e => h.ne' (by rw [e]; rfl)
  exact (Module.Dual.finrank_ker_add_one_of_ne_zero hf).trans (Module.finrank_pi ℝ)

lemma reindex {G : Type} [Group G] [MulAction G ι]
    (hm : ∀ (g : G) (w : ι), m (g • w) = m w) (g : G) (x : ι → ℝ) :
    (∑ w, (m w : ℝ) * x (g • w)) = ∑ w, (m w : ℝ) * x w := by
  simpa only [MulAction.toPerm_apply, hm] using
    Equiv.sum_comp (MulAction.toPerm g) (fun w => (m w : ℝ) * x w)

end WeightedTrace

theorem OMA.solution : type_of% @OMA.S_mo_300624.main := by
  intro ι _ m hm L0
  refine ⟨WeightedTrace.exp_prod_iff m, ?_, ?_⟩
  · intro hι
    exact WeightedTrace.kernel_dim m hm
  · intro G _ _ hG g x hx
    exact (WeightedTrace.reindex m hG g⁻¹ x).trans hx
