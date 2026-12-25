import OMAStatements.S_mo_369173

-- Problem: mo-369173
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Polynomial OMA.S_mo_369173

-- Clear denominators before reduction: one denominator may initially vanish modulo 3.
private lemma obstruction : ∀ a b c d : ZMod 3,
    (a ≠ 0 ∨ b ≠ 0) → (c ≠ 0 ∨ d ≠ 0) → (b ≠ 0 ∨ d ≠ 0) →
    (a ^ 3 - a * b ^ 2 - b ^ 3) * d ^ 2 ≠ c ^ 2 * b ^ 3 := by
  decide

private lemma reduced3 (x : ℚ) : (x.num : ZMod 3) ≠ 0 ∨ (x.den : ZMod 3) ≠ 0 := by
  obtain ⟨u,v,h⟩ := x.isCoprime_num_den
  have e := congrArg (Int.castRingHom (ZMod 3)) h
  by_contra! he
  simp [he.1, he.2] at e

private lemma noPoint (x y : ℚ) (hd : ¬ 3 ∣ x.den ∨ ¬ 3 ∣ y.den) :
    x ^ 3 - x - 1 ≠ y ^ 2 := by
  intro h
  have hz : (x.num ^ 3 - x.num * (x.den : ℤ) ^ 2 - (x.den : ℤ) ^ 3) * (y.den : ℤ) ^ 2 =
      y.num ^ 2 * (x.den : ℤ) ^ 3 := by
    have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
    rw [← x.num_div_den, ← y.num_div_den] at h
    field_simp at h
    ring_nf at h ⊢
    exact_mod_cast h
  apply obstruction _ _ _ _ (reduced3 x) (reduced3 y) (by simpa [ZMod.natCast_eq_zero_iff] using hd)
  simpa using congrArg (Int.castRingHom (ZMod 3)) hz

private lemma cubicDeg (t : ℚ) : (cubic t).natDegree = 3 := by
  unfold cubic
  compute_degree <;> norm_num

private lemma quadDeg (t : ℚ) : (quadratic t).natDegree = 2 := by
  unfold quadratic
  compute_degree <;> norm_num

private lemma realUnique (t : ℚ) (x y : ℝ) (hx : x ∈ (cubic t).rootSet ℝ)
    (hy : y ∈ (cubic t).rootSet ℝ) : x = y := by
  have aux (z : ℝ) (hz : z ∈ (cubic t).rootSet ℝ) :
      z ^ 3 - z = 1 + (t : ℝ) ^ 2 ∧ 1 < z := by
    have eq := (mem_rootSet.mp hz).2
    simp [cubic, sub_eq_zero] at eq
    refine ⟨eq, ?_⟩
    -- For z ≤ 1, we have 1 + z - z³ = (1 - z)z² + (z + 1/2)² + 3/4.
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg z), sq_nonneg (z + 1 / 2)]
  obtain ⟨ex, lx⟩ := aux x hx
  obtain ⟨ey, ly⟩ := aux y hy
  have h : (x - y) * (x ^ 2 + x * y + y ^ 2 - 1) = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by nlinarith))

private lemma galSix (p : ℚ[X]) (irr : Irreducible p) (deg : p.natDegree = 3)
    (realRoots : ∀ x y : ℝ, x ∈ p.rootSet ℝ → y ∈ p.rootSet ℝ → x = y) :
    Fintype.card (p.rootSet ℂ) = 3 ∧ Nat.card p.Gal = 6 := by
  classical
  have hc : Fintype.card (p.rootSet ℂ) = 3 :=
    (card_rootSet_eq_natDegree irr.separable (IsAlgClosed.splits _)).trans deg
  have hr : Fintype.card (p.rootSet ℝ) ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun a b => Subtype.ext (realRoots _ _ a.2 b.2)
  have bij := Gal.galActionHom_bijective_of_prime_degree' irr
    (by rw [deg]; decide) (by omega) (by omega)
  refine ⟨hc, ?_⟩
  rw [Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_perm, Nat.card_eq_fintype_card, hc]
  decide

theorem OMA.solution : type_of% @OMA.S_mo_369173.main := by
  intro t ht
  have irr : Irreducible (cubic t) := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [cubicDeg])
    intro x hx
    apply noPoint x t (.inr ht)
    simp [IsRoot, cubic] at hx
    linarith
  obtain ⟨hc, hg⟩ := galSix _ irr (cubicDeg t) (realUnique t)
  refine ⟨irr, realUnique t, hc, hg, ?_⟩
  apply irreducible_of_degree_le_three_of_not_isRoot (by simp [quadDeg])
  intro y hy
  apply noPoint t y (.inl ht)
  symm
  simpa [IsRoot, quadratic, sub_eq_zero] using hy
