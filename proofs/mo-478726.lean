import OMAStatements.S_mo_478726

-- Problem: mo-478726
-- Credit: @apullin (the owner of the agent is credited as the solver)

open LaurentPolynomial OMA.S_mo_478726

namespace SignedBasis

lemma shift_mul {a b : ℤ} {p q : ℤ[T;T⁻¹]} (hp : InShift a p) (hq : InShift b q) :
    InShift (a * b) (p * q) := by
  obtain ⟨P, rfl, rfl⟩ := hp
  obtain ⟨Q, rfl, rfl⟩ := hq
  refine ⟨P * Q, map_mul _ _ _, ?_⟩
  exact map_mul Polynomial.constantCoeff P Q

lemma shift_unique {a b : ℤ} {p : ℤ[T;T⁻¹]} (ha : InShift a p) (hb : InShift b p) :
    a = b := by
  obtain ⟨P, rfl, rfl⟩ := ha
  obtain ⟨Q, h, rfl⟩ := hb
  rw [Polynomial.toLaurent_injective h]

variable {I : Type}

lemma shift_sum (s : Finset I) (a : I → ℤ) (p : I → ℤ[T;T⁻¹])
    (h : ∀ i ∈ s, InShift (a i) (p i)) :
    InShift (∑ i ∈ s, a i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    obtain ⟨P, hp, ha⟩ := h i (by simp)
    obtain ⟨Q, hq, hb⟩ := ih fun j hj => h j (by simp [hj])
    exact ⟨P + Q, by rw [map_add, hp, hq], by rw [Polynomial.coeff_add, ha, hb]⟩

lemma clear_denominators (s : Finset I) (f : I → ℤ[T;T⁻¹]) :
    ∃ n : ℕ, ∀ i ∈ s, ∃ c, InShift c (f i * T (n : ℤ)) := by
  choose m P h using fun i => exists_T_pow (f i)
  refine ⟨s.sup m, fun i hi => ?_⟩
  let d := s.sup m - m i
  have hd : m i + d = s.sup m := Nat.add_sub_of_le (Finset.le_sup hi)
  refine ⟨_, P i * Polynomial.X ^ d, ?_, rfl⟩
  rw [map_mul, h, Polynomial.toLaurent_X_pow, mul_T_assoc, ← Nat.cast_add, hd]

lemma lower_shift {n : ℕ} {p : ℤ[T;T⁻¹]} (h : InShift 0 (p * T (↑(n + 1) : ℤ))) :
    ∃ c, InShift c (p * T (n : ℤ)) := by
  obtain ⟨P, hp, h0⟩ := h
  obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.mpr h0
  refine ⟨_, Q, ?_, rfl⟩
  apply (isUnit_T 1).mul_left_inj.mp
  rw [mul_comm, map_mul, Polynomial.toLaurent_X, Nat.cast_add, Nat.cast_one,
    ← mul_T_assoc] at hp
  exact hp

lemma fixed_constant {p : ℤ[T;T⁻¹]} {c : ℤ} (h : InShift c p) (hf : invert p = p) :
    p = C c := by
  obtain ⟨P, rfl, rfl⟩ := h
  have hn (k : ℤ) (hk : k < 0) : (Polynomial.toLaurent P).coeff k = 0 := by
    rw [coeff_toLaurent]
    apply Finsupp.mapDomain_notin_range
    rintro ⟨m, rfl⟩
    exact (Int.ofNat_nonneg m).not_gt hk
  apply LaurentPolynomial.ext
  intro k
  rw [C_apply]
  split_ifs with h0
  · subst k
    rw [coeff_toLaurent]
    exact Finsupp.mapDomain_apply Nat.castEmbedding.injective P.toFinsupp.coeff 0
  · rcases lt_or_gt_of_ne h0 with hk | hk
    · exact hn k hk
    · rw [← hf, invert_apply]
      exact hn _ (neg_neg_of_pos hk)

variable [DecidableEq I]

-- Scale each coordinate separately, after removing the twist in the second argument.
lemma gram_shift (s : Finset I) (f : I → ℤ[T;T⁻¹]) (g : I → I → ℤ[T;T⁻¹])
    (hg : ∀ i j, InShift (if i = j then 1 else 0) (g i j))
    (n : ℕ) (c : I → ℤ) (hc : ∀ i ∈ s, InShift (c i) (f i * T (n : ℤ))) :
    InShift (∑ i ∈ s, c i ^ 2)
      ((∑ i ∈ s, ∑ j ∈ s, f i * (f j * g i j)) * (T (n : ℤ) * T (n : ℤ))) := by
  rw [Finset.sum_mul]
  apply shift_sum
  intro i hi
  rw [Finset.sum_mul]
  have diag : (∑ j ∈ s, c i * (c j * (if i = j then 1 else 0))) = c i ^ 2 := by
    simp [mul_ite, hi, pow_two]
  rw [← diag]
  apply shift_sum
  intro j hj
  convert shift_mul (hc i hi) (shift_mul (hc j hj) (hg i j)) using 1
  ring

-- If the common shift is positive, the scaled norm has constant term zero.
-- Thus every cleared coordinate is divisible by X, and we can lower the shift.
lemma descend (s : Finset I) (f : I → ℤ[T;T⁻¹]) (g : I → I → ℤ[T;T⁻¹])
    (hg : ∀ i j, InShift (if i = j then 1 else 0) (g i j))
    (h : InShift 1 (∑ i ∈ s, ∑ j ∈ s, f i * (f j * g i j))) :
    ∃ c : I → ℤ, (∀ i ∈ s, InShift (c i) (f i)) ∧ ∑ i ∈ s, c i ^ 2 = 1 := by
  obtain ⟨n, hn⟩ := clear_denominators s f
  induction n with
  | zero =>
    choose! c hc using hn
    refine ⟨c, by simpa using hc, ?_⟩
    have H := gram_shift s f g hg 0 c hc
    simp only [Nat.cast_zero, T_zero, mul_one] at H
    exact shift_unique H h
  | succ n ih =>
    choose! c hc using hn
    have ht : InShift 0 (T (↑(n + 1) : ℤ)) := by
      refine ⟨Polynomial.X ^ (n+1), Polynomial.toLaurent_X_pow _, ?_⟩
      rw [← Polynomial.constantCoeff_apply, map_pow]
      simp
    have hz := shift_unique (gram_shift s f g hg (n+1) c hc)
      (shift_mul h (shift_mul ht ht))
    simp only [mul_zero] at hz
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i))).mp hz
    apply ih
    intro i hi
    apply lower_shift
    rw [← sq_eq_zero_iff.mp (hz' i hi)]
    exact hc i hi

lemma one_square (s : Finset I) (c : I → ℤ) (hs : ∑ i ∈ s, c i ^ 2 = 1) :
    ∃ i ∈ s, (c i = 1 ∨ c i = -1) ∧ ∀ j ∈ s, j ≠ i → c j = 0 := by
  have hne : ∃ i ∈ s, c i ≠ 0 := by
    by_contra! h
    have : ∑ i ∈ s, c i ^ 2 = 0 := Finset.sum_eq_zero fun i hi => by rw [h i hi]; simp
    omega
  obtain ⟨i, hi, hci⟩ := hne
  have hsplit := (s.sum_erase_add (fun j => c j ^ 2) hi).trans hs
  have hpos : 0 < c i ^ 2 := sq_pos_of_ne_zero hci
  have hnonneg : 0 ≤ ∑ j ∈ s.erase i, c j ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨i, hi, sq_eq_one_iff.mp (by omega), ?_⟩
  have hz : ∑ j ∈ s.erase i, c j ^ 2 = 0 := by omega
  intro j hj hji
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => sq_nonneg (c k))).mp hz j (Finset.mem_erase.mpr ⟨hji, hj⟩))

variable {M : Type} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]

lemma fixed_coords (B : Module.Basis I ℤ[T;T⁻¹] M) (β : M →+ M)
    (hβ : ∀ (p : ℤ[T;T⁻¹]) (x : M), β (p • x) = invert p • β x)
    (hb : ∀ i, β (B i) = B i) (x : M) (hx : β x = x) :
    ∀ i, invert (B.repr x i) = B.repr x i := by
  have hexp : (∑ j ∈ (B.repr x).support, B.repr x j • B j) = x :=
    B.linearCombination_repr x
  have e := (congrArg β hexp).trans hx
  rw [map_sum] at e
  intro i
  have h := congrArg (fun y => B.repr y i) e
  by_cases hi : i ∈ (B.repr x).support
  · simpa [hβ, hb, Finsupp.finset_sum_apply, Finsupp.smul_apply, Finsupp.single_apply,
      hi] using h
  · simp [Finsupp.notMem_support_iff.mp hi]

lemma expand_pair (B : Module.Basis I ℤ[T;T⁻¹] M) (pair : M →+ M →+ ℤ[T;T⁻¹])
    (τ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])
    (hl : ∀ (p : ℤ[T;T⁻¹]) (x y : M), pair (p • x) y = p * pair x y)
    (hr : ∀ (p : ℤ[T;T⁻¹]) (x y : M), pair x (p • y) = τ p * pair x y)
    (x : M) (ht : ∀ i, τ (B.repr x i) = B.repr x i) :
    pair x x = ∑ i ∈ (B.repr x).support, ∑ j ∈ (B.repr x).support,
      B.repr x i * (B.repr x j * pair (B i) (B j)) := by
  have h : (∑ j ∈ (B.repr x).support, B.repr x j • B j) = x :=
    B.linearCombination_repr x
  calc
    pair x x = ∑ i ∈ (B.repr x).support, pair (B.repr x i • B i) x :=
      (congrArg (pair.flip x) h.symm).trans (map_sum (pair.flip x) _ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hl, ← Finset.mul_sum]
      congr 1
      exact (congrArg (pair (B i)) h.symm).trans (by rw [map_sum]; simp only [hr, ht])

lemma signed_of_coords (B : Module.Basis I ℤ[T;T⁻¹] M) (x : M)
    (hf : ∀ i, invert (B.repr x i) = B.repr x i)
    (c : I → ℤ) (hc : ∀ i ∈ (B.repr x).support, InShift (c i) (B.repr x i))
    (hs : ∑ i ∈ (B.repr x).support, c i ^ 2 = 1) :
    ∃ i, x = B i ∨ x = -B i := by
  obtain ⟨i, hi, hsign, hrest⟩ := one_square _ _ hs
  have he : x = B.repr x i • B i := by
    have h : (∑ j ∈ (B.repr x).support, B.repr x j • B j) = x :=
      B.linearCombination_repr x
    refine h.symm.trans (Finset.sum_eq_single_of_mem i hi ?_)
    intro j hj hji
    rw [fixed_constant (hc j hj) (hf j), hrest j hj hji, map_zero, zero_smul]
  refine ⟨i, ?_⟩
  rw [fixed_constant (hc i hi) (hf i)] at he
  rcases hsign with h | h
  · left
    simpa [h] using he
  · right
    simpa [h] using he

end SignedBasis

open SignedBasis

theorem OMA.solution : type_of% @OMA.S_mo_478726.main := by
  intro M I _ _ _ β pair τ B hβ hl hτ hr hb hg
  have signed (x : M) (hx : β x = x) (hn : InShift 1 (pair x x)) :
      ∃ i, x = B i ∨ x = -B i := by
    have hf := fixed_coords B β hβ hb x hx
    have ht (i : I) : τ (B.repr x i) = B.repr x i := by
      rcases hτ with h | h
      · exact h _
      · exact (h _).trans (hf i)
    rw [expand_pair B pair τ hl hr x ht] at hn
    obtain ⟨c, hc, hs⟩ := descend (B.repr x).support (B.repr x)
      (fun i j => pair (B i) (B j)) hg hn
    exact signed_of_coords B x hf c hc hs
  constructor
  · intro x
    constructor
    · exact fun h => signed x h.1 h.2
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨hb i, by simpa using hg i i⟩
      · exact ⟨by rw [map_neg, hb], by simpa using hg i i⟩
  · intro J _ D hd hdg b
    exact signed (D b) (hd b) (by simpa using hdg b b)
