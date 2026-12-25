import OMAStatements.S_mo_185624

-- Problem: mo-185624
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Module OMA.S_mo_185624

universe u

private theorem filtration_rank (k : Type u) [Field k] (V : Type u)
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (w : ℕ)
    (F : Fin (w + 2) → Submodule k V) (hF : Antitone F)
    (h0 : F 0 = ⊤) (hl : F (Fin.last (w + 1)) = ⊥) :
    finrank k V = ∑ p : Fin (w + 1), finrank k
      (F p.castSucc ⧸ (F p.succ).comap (F p.castSucc).subtype) := by
  -- Split the total rank sum at opposite endpoints and cancel the common tail.
  have ends := (Fin.sum_univ_succ (fun i => finrank k (F i))).symm.trans
    (Fin.sum_univ_castSucc (fun i => finrank k (F i)))
  rw [h0, hl, finrank_top, finrank_bot, add_zero] at ends
  apply Nat.add_right_cancel (m := ∑ p : Fin (w + 1), finrank k (F p.succ))
  rw [ends, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := Submodule.comapSubtypeEquivOfLe (hF p.castSucc_le_succ)
  rw [← e.finrank_eq, Submodule.finrank_quotient_add_finrank]

private theorem symmetric_sum (w : ℕ) (h : Fin (w + 1) → ℕ)
    (hs : ∀ p, h p = h p.rev) :
    (Odd w → Even (∑ p, h p)) ∧
    (∀ (m : ℕ) (hw : w = 2 * m), (∑ p, h p) % 2 = h ⟨m, by omega⟩ % 2) := by
  -- Count each two-element orbit twice, then add the fixed points separately.
  let a := fun p : Fin (w + 1) => if p < p.rev then h p else 0
  have splitSum : (∑ p, h p) = (∑ p, a p) + (∑ p, a p) +
      ∑ p : Fin (w + 1), if p = p.rev then h p else 0 := by
    have perm : (∑ p : Fin (w + 1), a p.rev) = ∑ p, a p := Equiv.sum_comp Fin.revPerm a
    nth_rw 2 [← perm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy p p.rev with hp | hp | hp
    · simp [a, hp, hp.not_gt, hp.ne]
    · simp [a, ← hp]
    · simp [a, hp, hp.not_gt, hp.ne', hs p]
  rw [splitSum]
  constructor
  · rintro ⟨m, hm⟩
    have nofix (p : Fin (w + 1)) : p ≠ p.rev := by
      have := Fin.val_rev p
      omega
    simp only [if_neg (nofix _), Finset.sum_const_zero, add_zero]
    exact ⟨_, rfl⟩
  · intro m hw
    let c : Fin (w + 1) := ⟨m, by omega⟩
    have fix (p : Fin (w + 1)) : p = p.rev ↔ p = c := by
      simp only [Fin.ext_iff, Fin.val_rev, c]
      omega
    simp_rw [fix]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ c)]
    change _ = h c % 2
    omega

private theorem purity_rules (q : ℝ) (hq : 1 < q) (w v : ℤ) (z t : ℂ) :
    (IsPure q w z → IsPure q v t → IsPure q (w + v) (z * t)) ∧
    (IsPure q w z → IsPure q (-w) z⁻¹) ∧
    (IsPure q w z → IsPure q (w - 2) ((q : ℂ)⁻¹ * z)) ∧
    (IsPure q w z → IsPure q v z → w = v) ∧
    (IsPure q w z → (q : ℂ) ^ w / z = star z) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr : 1 < Real.sqrt q := by simpa using Real.sqrt_lt_sqrt zero_le_one hq
  have hr0 := (zero_lt_one.trans hr).ne'
  have sq : Real.sqrt q ^ (2 : ℤ) = q := by
    norm_cast
    exact Real.sq_sqrt hq0.le
  unfold IsPure
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hz ht
    rw [norm_mul, hz, ht, zpow_add₀ hr0]
  · intro hz
    rw [norm_inv, hz, zpow_neg]
  · intro hz
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0,
      hz, zpow_sub₀ hr0, sq, div_eq_mul_inv, mul_comm]
  · intro hz hv
    exact (zpow_right_strictMono₀ hr).injective (hz.symm.trans hv)
  · intro hz
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ zpow_ne_zero w hr0)
    apply (div_eq_iff hn).2
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz,
      ← Complex.ofReal_zpow, ← zpow_natCast, zpow_comm]
    norm_num [Real.sq_sqrt hq0.le]

theorem OMA.solution : type_of% @OMA.S_mo_185624.main := by
  exact ⟨filtration_rank, symmetric_sum, purity_rules⟩
