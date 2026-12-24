import OMAStatements.S_mo_471244

-- Problem: mo-471244
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_471244

private lemma genus_eq (d : ℕ) (hd : 4 ≤ d) :
    3 ≤ fermatGenus d ∧ 2 * (fermatGenus d : ℤ) - 2 =
    (d : ℤ) ^ 2 * (-2) + 3 * (d : ℤ) * ((d : ℤ) - 1) := by
  have h : 2 * fermatGenus d = (d - 1) * (d - 2) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self (d - 1)).two_dvd
  constructor
  · have := Nat.mul_le_mul (show 3 ≤ d - 1 by omega) (show 2 ≤ d - 2 by omega)
    omega
  · have he := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub (show 2 ≤ d by omega)] at he
    linarith

private lemma faithful_action {K : Type} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : 1 ≤ d) {ζ : K} (hζ : IsPrimitiveRoot ζ d)
    (g : ZMod d × ZMod d)
    (h : ∀ p : fermatPt K d, ∃ c : Kˣ, ∀ i,
      (fermatAct hd ζ hζ.pow_eq_one g p).1 i = (c : K) * p.1 i) : g = 0 := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := d) hd
  have hn : t ≠ 0 := by
    intro e
    simp [e, zero_pow (NeZero.ne d)] at ht
  have trivial_exp (a : ZMod d) (ha : ζ ^ a.val * t = t) : a = 0 := by
    have e : ζ ^ a.val = 1 := mul_right_cancel₀ hn (ha.trans (one_mul t).symm)
    exact (ZMod.val_eq_zero a).mp
      (Nat.eq_zero_of_dvd_of_lt ((hζ.pow_eq_one_iff_dvd _).mp e) a.val_lt)
  let p : fermatPt K d := ⟨![t, 0, 1], by simp [ht, zero_pow (NeZero.ne d)]⟩
  let q : fermatPt K d := ⟨![0, t, 1], by simp [ht, zero_pow (NeZero.ne d)]⟩
  obtain ⟨c, hc⟩ := h p
  obtain ⟨u, hu⟩ := h q
  have hc1 : (c : K) = 1 := by simpa [fermatAct, p] using (hc 2).symm
  have hu1 : (u : K) = 1 := by simpa [fermatAct, q] using (hu 2).symm
  apply Prod.ext
  · apply trivial_exp g.1
    simpa [fermatAct, p, hc1] using hc 0
  · apply trivial_exp g.2
    simpa [fermatAct, q, hu1] using hu 1

private lemma invariant {K : Type} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ d) (g : ZMod d × ZMod d) (p : fermatPt K d) :
    fermatQuot (fermatAct hd ζ hζ.pow_eq_one g p) = fermatQuot p := by
  have e (a : ℕ) : (ζ ^ a) ^ d = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  simp [fermatQuot, fermatAct, mul_pow, e]

private lemma same_power {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ d) {x y : K} (h : x ^ d = y ^ d) :
    ∃ a : ZMod d, ζ ^ a.val * y = x := by
  have hx := (Polynomial.mem_nthRoots hd).2 h
  rw [hζ.nthRoots_eq (α := y) rfl, Multiset.mem_map] at hx
  obtain ⟨k, hk, e⟩ := hx
  exact ⟨k, by rwa [ZMod.val_natCast_of_lt (Multiset.mem_range.mp hk)]⟩

private lemma separate {K : Type} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ d) (p q : fermatPt K d)
    (hp : p.1 2 ≠ 0) (hq : q.1 2 ≠ 0)
    (he : ∃ c : Kˣ, ∀ i, fermatQuot p i = (c : K) * fermatQuot q i) :
    ∃ (g : ZMod d × ZMod d) (u : Kˣ), ∀ i,
      (fermatAct hd ζ hζ.pow_eq_one g q).1 i = (u : K) * p.1 i := by
  obtain ⟨c, hc⟩ := he
  have eq (i : Fin 3) : p.1 i ^ d = (c : K) * q.1 i ^ d := by
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
  let u := Units.mk0 (q.1 2 / p.1 2) (div_ne_zero hq hp)
  have hu : (u : K) * p.1 2 = q.1 2 := div_mul_cancel₀ _ hp
  have scale : (u : K) ^ d * (c : K) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero d hq)
    rw [mul_assoc, ← eq 2, ← mul_pow, hu, one_mul]
  have step (i : Fin 3) : ∃ a : ZMod d, ζ ^ a.val * q.1 i = (u : K) * p.1 i := by
    apply same_power hd hζ
    rw [mul_pow, eq, ← mul_assoc, scale, one_mul]
  obtain ⟨a, ha⟩ := step 0
  obtain ⟨b, hb⟩ := step 1
  refine ⟨(a,b), u, ?_⟩
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hu.symm

private lemma hj_split {n : ℕ} (b : Fin (n+2) → ℕ) (v : Fin (n+2) → ℝ) :
    hjQuad b v = -(b 0 : ℝ) * v 0 ^ 2 + 2 * v 0 * v (0 : Fin (n+1)).succ +
      hjQuad (fun i : Fin (n+1) => b i.succ) (fun i => v i.succ) := by
  have row (j : Fin (n+1)) : hjMatrix b 0 j.succ = if j = 0 then 1 else 0 := by
    simp [hjMatrix, ← Fin.val_eq_zero_iff, Ne.symm (Fin.succ_ne_zero j)]
  have col (i : Fin (n+1)) : hjMatrix b i.succ 0 = if i = 0 then 1 else 0 := by
    simp [hjMatrix, ← Fin.val_eq_zero_iff]
  have blk (i j : Fin (n+1)) : hjMatrix b i.succ j.succ =
      hjMatrix (fun k : Fin (n+1) => b k.succ) i j := by
    simp [hjMatrix]
  have diag : hjMatrix b 0 0 = -(b 0 : ℝ) := by simp [hjMatrix]
  simp only [hjQuad, Fin.sum_univ_succ (n := n+1), row, col, blk, diag,
    Finset.sum_add_distrib]
  simp [mul_ite, ite_mul]
  <;> ring

-- Retaining the first square lets it complete a square with the next vertex.
private lemma hj_strict {n : ℕ} (b : Fin (n+1) → ℕ) (hb : ∀ i, 2 ≤ b i)
    (v : Fin (n+1) → ℝ) (hv : v ≠ 0) : hjQuad b v + v 0 ^ 2 < 0 := by
  induction n with
  | zero =>
    have h : v 0 ≠ 0 := by
      intro e
      exact hv (funext fun i => by fin_cases i; exact e)
    have hb0 : (2 : ℝ) ≤ b 0 := by exact_mod_cast hb 0
    simp [hjQuad, hjMatrix]
    nlinarith [mul_le_mul_of_nonneg_right hb0 (sq_nonneg (v 0)), sq_pos_of_ne_zero h]
  | succ n ih =>
    have hb0 : (2 : ℝ) ≤ b 0 := by exact_mod_cast hb 0
    have hmul := mul_le_mul_of_nonneg_right hb0 (sq_nonneg (v 0))
    rw [hj_split]
    by_cases ht : (fun i : Fin (n+1) => v i.succ) = 0
    · have h : v 0 ≠ 0 := by
        intro e
        apply hv
        funext i
        exact Fin.cases e (fun j => congrFun ht j) i
      have hz : v (0 : Fin (n+1)).succ = 0 := congrFun ht 0
      rw [ht, hz]
      simp [hjQuad]
      nlinarith [sq_pos_of_ne_zero h]
    · have h := ih (fun i => b i.succ) (fun i => hb i.succ) (fun i => v i.succ) ht
      nlinarith [sq_nonneg (v 0 - v (0 : Fin (n+1)).succ)]

private lemma hj_det {r : ℕ} (b : Fin r → ℕ)
    (hz : ∀ v : Fin r → ℝ, hjQuad b v = 0 ↔ v = 0) : (hjMatrix b).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hv
  apply (hz v).mp
  have eq : hjQuad b v = v ⬝ᵥ (hjMatrix b).mulVec v := by
    simp only [hjQuad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [eq, he, dotProduct_zero]

theorem OMA.solution : type_of% @OMA.S_mo_471244.main := by
  refine ⟨genus_eq, ?_, ?_, by norm_num, ?_⟩
  · intro K _ _ d hd ζ hζ
    have hd' : 1 ≤ d := by omega
    exact ⟨faithful_action hd' hζ, invariant hd' hζ, fun p => p.2.1, separate hd' hζ⟩
  · intro r b hr hb
    obtain _ | n := r
    · omega
    have neg (v : Fin (n+1) → ℝ) (hv : v ≠ 0) : hjQuad b v < 0 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) (hj_strict b hb v hv)
    have hz (v : Fin (n+1) → ℝ) : hjQuad b v = 0 ↔ v = 0 := by
      constructor
      · exact fun e => by_contra fun hv => (neg v hv).ne e
      · rintro rfl
        simp [hjQuad]
    refine ⟨?_, hz, hj_det b hz, ?_⟩
    · intro v
      by_cases h : v = 0
      · exact ((hz v).mpr h).le
      · exact (neg v h).le
    · intro i
      have hi : 0 < b i := lt_of_lt_of_le (by decide : 0 < 2) (hb i)
      simp [hjMatrix, hi]
  · intro a b
    refine ⟨⟨?_, ?_⟩, by omega⟩
    · intro h
      constructor
      · simpa [fiberForm] using h 0 1 le_rfl zero_le_one
      · simpa [fiberForm] using h 1 0 zero_le_one le_rfl
    · rintro ⟨ha, hb⟩ x y hx hy
      exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hx)
