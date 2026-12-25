import OMAStatements.S_mo_412789

-- Problem: mo-412789
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_412789 Matrix

namespace Cartan412789

lemma firstDim (p q : ℕ) :
    ((p + q) ^ 2 - 1) - (p ^ 2 + q ^ 2 - 1) = 2 * p * q := by
  rw [show (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * p * q by ring]
  by_cases h : p ^ 2 + q ^ 2 = 0
  · simp at h
    simp [h.1, h.2]
  omega

lemma otherDim (n : ℕ) (hn : 1 ≤ n) :
    2 ∣ (n - 1) * (n + 2) ∧
    2 * (n ^ 2 - 1) - n * (n - 1) = (n - 1) * (n + 2) ∧
    (4 * n ^ 2 - 1) - n * (2 * n + 1) = (n - 1) * (2 * n + 1) ∧ 78 - 52 = 26 := by
  obtain _ | n := n
  · omega
  rw [Nat.succ_sub_one]
  refine ⟨?_, ?_, ?_, rfl⟩
  · rcases show 2 ∣ n ∨ 2 ∣ (n.succ + 2) by omega with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  · rw [Nat.mul_sub, Nat.sub_sub]
    ring_nf
    omega
  · rw [Nat.sub_sub]
    ring_nf
    omega

variable {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ)

lemma conjTwice : conjInv (conjInv X) = X := by
  ext i j
  simp [conjInv]

lemma conjBracket : conjInv (lbr X Y) = lbr (conjInv X) (conjInv Y) := by
  apply Matrix.ext
  intro i j
  simp [conjInv, lbr, Matrix.mul_apply, star_sum, mul_comm]

lemma conjSU (hX : inSU m X) : inSU m (conjInv X) := by
  constructor
  · apply Matrix.ext
    intro i j
    simpa [conjInv] using congrArg star (congrFun (congrFun hX.1 i) j)
  · simpa [trace, conjInv, star_sum] using congrArg star hX.2

lemma bracketSU (hX : inSU m X) (hY : inSU m Y) : inSU m (lbr X Y) := by
  constructor
  · simp [lbr, hX.1, hY.1]
  · rw [lbr, trace_sub, trace_mul_comm, sub_self]

lemma splitSU (hX : inSU m X) :
    ∃ K P : Matrix (Fin m) (Fin m) ℂ,
      inSU m K ∧ inSU m P ∧ conjInv K = K ∧ conjInv P = -P ∧ X = K + P ∧
      ∀ K' P', conjInv K' = K' → conjInv P' = -P' → X = K' + P' → K' = K ∧ P' = P := by
  have hY := conjSU X hX
  refine ⟨(2 : ℂ)⁻¹ • (X + conjInv X), (2 : ℂ)⁻¹ • (X - conjInv X),
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [conjTranspose_smul, hX.1, hY.1, add_comm]
  · simp [trace_smul, hX.2, hY.2]
  · simp [conjTranspose_smul, hX.1, hY.1, sub_eq_add_neg, add_comm]
  · simp [trace_smul, hX.2, hY.2]
  · apply Matrix.ext
    intro i j
    simp [conjInv, add_comm]
  · apply Matrix.ext
    intro i j
    simp [conjInv]
    <;> ring
  · apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · intro K P hk hp he
    have hc : conjInv X = K - P := by
      rw [he, show conjInv (K + P) = conjInv K + conjInv P by
        apply Matrix.ext
        intro i j
        simp [conjInv], hk, hp, sub_eq_add_neg]
    rw [hc, he]
    constructor <;> apply Matrix.ext <;> intro i j <;>
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

lemma blockFacts {p q : ℕ} (X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    blockInv (blockInv X) = X ∧
    blockInv (lbrS X Y) = lbrS (blockInv X) (blockInv Y) ∧
    (Xᴴ = -X ∧ X.trace = 0 → (blockInv X)ᴴ = -blockInv X ∧ (blockInv X).trace = 0) := by
  have sq : blockJ p q * blockJ p q = 1 := by
    simp [blockJ, fromBlocks_multiply, fromBlocks_one]
  have adj : (blockJ p q)ᴴ = blockJ p q := by
    simp [blockJ, fromBlocks_conjTranspose]
  unfold blockInv lbrS
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc (blockJ p q) (blockJ p q * X),
      ← Matrix.mul_assoc, sq, Matrix.one_mul, Matrix.mul_assoc, sq, Matrix.mul_one]
  · have mul (A B : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
        blockJ p q * A * blockJ p q * (blockJ p q * B * blockJ p q) =
          blockJ p q * (A * B) * blockJ p q := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (blockJ p q) (blockJ p q), sq, Matrix.one_mul]
    rw [mul_sub, sub_mul, mul, mul]
  · rintro ⟨hx, ht⟩
    constructor
    · simp [adj, hx, Matrix.mul_assoc]
    · rw [trace_mul_cycle, sq, Matrix.one_mul, ht]

lemma signs {n : Type} [Fintype n] (X Y : Matrix n n ℂ)
    (f : Matrix n n ℂ → Matrix n n ℂ)
    (hf : f (X * Y - Y * X) = f X * f Y - f Y * f X) :
    (f X = X → f Y = Y → f (X * Y - Y * X) = X * Y - Y * X) ∧
    (f X = X → f Y = -Y → f (X * Y - Y * X) = -(X * Y - Y * X)) ∧
    (f X = -X → f Y = -Y → f (X * Y - Y * X) = X * Y - Y * X) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hx hy <;> simp [hf, hx, hy] <;> abel

lemma bothSigns {n : Type} (X Z : Matrix n n ℂ) (h : Z = X) (h' : Z = -X) :
    X = 0 := by
  have e := h.symm.trans h'
  apply Matrix.ext
  intro i j
  have eq : X i j = -(X i j) := congrFun (congrFun e i) j
  have hz : 2 * X i j = 0 := by rw [two_mul, ← sub_neg_eq_add, ← eq, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

-- In the matrix unit basis only one column contributes to each mixed term.
lemma entryK (a b : Fin m) :
    lbr X (lbr Y (single a b (1 : ℂ))) a b =
      (X * Y) a a - X a a * Y b b - (Y a a * X b b - (Y * X) b b) := by
  have h (A B : Matrix (Fin m) (Fin m) ℂ) :
      (A * single a b (1 : ℂ) * B) a b = A a a * B b b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  unfold lbr
  rw [mul_sub, sub_mul, ← Matrix.mul_assoc X Y, ← Matrix.mul_assoc X (single a b (1 : ℂ)),
    Matrix.mul_assoc (single a b (1 : ℂ)) Y]
  simp [h]

lemma killingFormula :
    killingMat m X Y = 2 * (m : ℂ) * (X * Y).trace - 2 * X.trace * Y.trace := by
  unfold killingMat
  simp only [entryK, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have h := trace_mul_comm Y X
  simp only [trace, diag_apply] at h ⊢
  rw [h]
  ring

lemma traceSquare (hX : Xᴴ = -X) :
    (X * X).trace = -((∑ i, ∑ j, Complex.normSq (X i j) : ℝ) : ℂ) := by
  have ht : (X * Xᴴ).trace = ((∑ i, ∑ j, Complex.normSq (X i j) : ℝ) : ℂ) := by
    simp [trace, Matrix.mul_apply, Complex.mul_conj]
  rw [hX, Matrix.mul_neg, trace_neg] at ht
  rw [← ht, neg_neg]

lemma killingNegative (hX : inSU m X) :
    (killingMat m X X).im = 0 ∧
    (killingMat m X X).re = -2 * (m : ℝ) * ∑ i, ∑ j, Complex.normSq (X i j) ∧
    (killingMat m X X).re ≤ 0 ∧
    (1 ≤ m → ((killingMat m X X).re = 0 ↔ X = 0)) := by
  let s : ℝ := ∑ i, ∑ j, Complex.normSq (X i j)
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hk : killingMat m X X = ((-2 * (m : ℝ) * s : ℝ) : ℂ) := by
    rw [killingFormula, hX.2, traceSquare X hX.1]
    push_cast
    dsimp [s]
    push_cast
    ring
  rw [hk, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, rfl, mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) hs, ?_⟩
  intro hm
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right (mul_ne_zero (by norm_num) hm')]
  unfold s
  have hrow (i : Fin m) : (∑ j, Complex.normSq (X i j)) = 0 ↔ ∀ j, X i j = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (X i j))]
    simp
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (X i j))]
  simp [hrow, ← Matrix.ext_iff]

end Cartan412789

open Cartan412789

theorem OMA.solution : type_of% @OMA.S_mo_412789.main := by
  refine ⟨firstDim, otherDim, ?_, ?_, ?_⟩
  · intro m X Y
    exact ⟨conjTwice X, conjBracket X Y, conjSU X, bracketSU X Y, splitSU X,
      signs X Y conjInv (conjBracket X Y)⟩
  · intro p q X Y
    obtain ⟨hi, hb, hs⟩ := blockFacts X Y
    obtain ⟨hpp, hpm, hmm⟩ := signs X Y blockInv hb
    exact ⟨hi, hb, hs, hpp, hpm, hmm, bothSigns X (blockInv X)⟩
  · intro m X Y
    refine ⟨killingFormula X Y, ?_, killingNegative X⟩
    intro ht
    simp [killingFormula, ht]
