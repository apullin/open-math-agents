import OMAStatements.S_mo_82459

-- Problem: mo-82459
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_82459 Finset Nat.Partition
namespace KummerCalc
noncomputable section

def P (n : ℕ) : ℚ := partCard n

@[simp] theorem P_zero : P 0 = 1 := by simp [P, partCard]

-- Mark one occurrence of a fixed part by passing to the partition with it removed.
theorem mark {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (f : Multiset ℕ → ℚ)
    (hf : ∀ s, k ∉ s → f s = 0) :
    (∑ p : Nat.Partition n, f p.parts) =
      ∑ q : Nat.Partition (n-k), f (k ::ₘ q.parts) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p : Nat.Partition n => k ∈ p.parts)]
  rw [show (∑ p : {p : Nat.Partition n // k ∉ p.parts}, f p.val.parts) = 0 from
    sum_eq_zero fun p _ => hf _ p.property, add_zero]
  symm
  exact Fintype.sum_equiv (partitionWithPartEquiv hk hn).symm _ _ fun q => by simp

theorem parts_total {n : ℕ} (p : Nat.Partition n) :
    (∑ k ∈ Icc 1 n, (p.parts.count k : ℚ) * k) = n := by
  have h : (∑ k ∈ p.parts.toFinset, p.parts.count k * k) = n := by
    simpa [p.parts_sum] using (sum_multiset_map_count p.parts id).symm
  rw [← sum_subset (s₁ := p.parts.toFinset) (by
    intro k hk
    have ht := Multiset.mem_toFinset.mp hk
    exact mem_Icc.mpr ⟨p.parts_pos ht, le_of_mem_parts ht⟩) (by
    intro k _ hk
    simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hk)])]
  exact_mod_cast h

def W (s : Multiset ℕ) : ℚ :=
  ∏ k ∈ s.toFinset, P k ^ s.count k / (Nat.factorial (s.count k) : ℚ)

theorem W_cons (k : ℕ) (s : Multiset ℕ) :
    ((k ::ₘ s).count k : ℚ) * W (k ::ₘ s) = P k * W s := by
  let f := fun (t : Multiset ℕ) (i : ℕ) => P i ^ t.count i / (Nat.factorial (t.count i) : ℚ)
  have hs : W s = ∏ i ∈ insert k s.toFinset, f s i := by
    by_cases h : k ∈ s.toFinset
    · rw [insert_eq_of_mem h]; rfl
    · rw [prod_insert h]
      simp only [Multiset.mem_toFinset] at h
      simp [f, W, Multiset.count_eq_zero.mpr h]
  rw [hs, show W (k ::ₘ s) = ∏ i ∈ insert k s.toFinset, f (k ::ₘ s) i by
    simp only [W, Multiset.toFinset_cons]; rfl]
  rw [← mul_prod_erase _ (f s) (mem_insert_self k _),
    ← mul_prod_erase _ (f (k ::ₘ s)) (mem_insert_self k _)]
  rw [prod_congr (s₂ := (insert k s.toFinset).erase k) (f := f (k ::ₘ s)) (g := f s)
    rfl (fun i hi => by simp [f, Multiset.count_cons, (mem_erase.mp hi).1])]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  simp only [f, Multiset.count_cons_self, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hn : ((s.count k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  <;> ring

-- A partition contributes once for each positive multiple of k that can be removed
-- in copies of k. Summing this count with weight k gives the divisor recurrence.
theorem count_total (n k : ℕ) (hk : 1 ≤ k) :
    (∑ p : Nat.Partition n, (p.parts.count k : ℚ)) =
      ∑ i ∈ Icc 1 n with k ∣ i, P (n-i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : k ≤ n
    · rw [mark hk h (fun s => (s.count k : ℚ)) (fun s hs => by
        simp [Multiset.count_eq_zero.mpr hs])]
      simp only [Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, sum_add_distrib,
        sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [ih (n-k) (by omega), add_comm]
      rw [← add_sum_erase _ (fun i => P (n-i)) (show k ∈ (Icc 1 n).filter (k ∣ ·) by
        simp [hk, h])]
      congr 1
      refine sum_bij' (fun i _ => i+k) (fun j _ => j-k) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_Icc] at hi
        exact mem_erase.mpr ⟨by omega, mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega, by omega⟩, dvd_add hi.2 (dvd_refl k)⟩⟩
      · intro j hj
        simp only [mem_erase, mem_filter, mem_Icc] at hj
        have hkj := Nat.le_of_dvd hj.2.1.1 hj.2.2
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
          (Nat.dvd_sub_iff_left hkj (dvd_refl k)).mpr hj.2.2⟩
      · intros; omega
      · intro j hj
        simp only [mem_erase, mem_filter, mem_Icc] at hj
        exact Nat.sub_add_cancel (Nat.le_of_dvd hj.2.1.1 hj.2.2)
      · intros; congr 1; omega
    · have he : (Icc 1 n).filter (k ∣ ·) = ∅ := by
        ext i
        simp only [mem_filter, mem_Icc, notMem_empty, iff_false]
        exact fun hi => h ((Nat.le_of_dvd hi.1.1 hi.2).trans hi.1.2)
      rw [he, sum_empty]
      exact sum_eq_zero fun p _ => by
        simp [Multiset.count_eq_zero.mpr (fun hm : k ∈ p.parts => h (le_of_mem_parts hm))]

theorem sigma_rec (n : ℕ) :
    (∑ i ∈ Icc 1 n, (sigma1 i : ℚ) * P (n-i)) = n * P n := by
  have hs (i : ℕ) (hi : i ∈ Icc 1 n) :
      i.divisors = (Icc 1 n).filter (· ∣ i) := by
    obtain ⟨hi1, hin⟩ := mem_Icc.mp hi
    ext k
    exact ⟨fun h => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
      (Nat.divisor_le h).trans hin⟩, (Nat.mem_divisors.mp h).1⟩,
      fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, by omega⟩⟩
  calc
    _ = ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if k ∣ i then (k : ℚ) * P (n-i) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [sigma1, hs i hi, Nat.cast_sum, sum_mul, sum_filter]
    _ = ∑ k ∈ Icc 1 n, ∑ p : Nat.Partition n, (p.parts.count k : ℚ) * k := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter, ← mul_sum, ← count_total n k (mem_Icc.mp hk).1,
        ← sum_mul, mul_comm]
    _ = _ := by
      rw [sum_comm]
      simp only [parts_total, sum_const, card_univ, nsmul_eq_mul]
      exact mul_comm _ _

-- L is the signed sum scaled by n instead of n^4.
def A (r : ℕ) : ℚ := (-1 : ℚ) ^ (r-1) * Nat.factorial (r-1)

def L (n : ℕ) : ℚ :=
  ∑ p : Nat.Partition n, (n : ℚ) * A p.parts.card * W p.parts

theorem mark_L {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    P k * L (n-k) = ∑ p : Nat.Partition n,
      (p.parts.count k : ℚ) * (n - (k : ℚ)) * A (p.parts.card - 1) * W p.parts := by
  rw [mark hk hn (fun s => (s.count k : ℚ) * (n - (k : ℚ)) * A (s.card - 1) * W s)
    (by intro s hs; simp [Multiset.count_eq_zero.mpr hs]), L, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Multiset.card_cons, Nat.add_sub_cancel, Nat.cast_sub hn]
  linear_combination -((n : ℚ) - k) * A p.parts.card * W_cons k p.parts

theorem A_step (r : ℕ) (hr : 2 ≤ r) :
    A r + ((r : ℚ) - 1) * A (r-1) = 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [add_comm 2]
  simp only [A, show t+2-1 = t+1 by omega, Nat.add_sub_cancel, Nat.factorial_succ,
    pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring

-- For r parts the marked weights sum to n*r - n. The factor r-1
-- advances the factorial, so all terms except the singleton cancel.
theorem cancel_parts {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    (n : ℚ) * A p.parts.card * W p.parts +
    (∑ k ∈ Icc 1 n, (p.parts.count k : ℚ) * (n - (k : ℚ)) *
      A (p.parts.card - 1) * W p.parts) =
    if p = indiscrete n then n * P n else 0 := by
  have hc : (∑ k ∈ Icc 1 n, (p.parts.count k : ℚ)) = p.parts.card := by
    exact_mod_cast Multiset.sum_count_eq_card (m := p.parts) (s := Icc 1 n)
      (fun _ h => mem_Icc.mpr ⟨p.parts_pos h, le_of_mem_parts h⟩)
  rw [← sum_mul, ← sum_mul]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hc, parts_total]
  split
  · rename_i he
    subst p
    simp [indiscrete_parts hn.ne', A, W]
  · rename_i he
    have hr : 2 ≤ p.parts.card := by
      by_contra! h
      interval_cases hcard : p.parts.card
      · have hz := Multiset.card_eq_zero.mp hcard
        have := p.parts_sum
        simp [hz] at this
        exact hn.ne this
      · obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp hcard
        have e : a = n := by simpa [ha] using p.parts_sum
        exact he (Nat.Partition.ext (by rw [ha, e, indiscrete_parts hn.ne']))
    linear_combination (n : ℚ) * W p.parts * A_step p.parts.card hr

theorem L_rec (n : ℕ) (hn : 0 < n) :
    L n + (∑ k ∈ Icc 1 n, P k * L (n-k)) = n * P n := by
  have h := fun (k : ℕ) (hk : k ∈ Icc 1 n) =>
    mark_L (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  rw [sum_congr rfl h, sum_comm, L, ← sum_add_distrib]
  simp_rw [cancel_parts hn]
  simp

-- The two recurrences determine the same sequence since P 0 = 1.
theorem L_eq_sigma (n : ℕ) : L n = (sigma1 n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; simp [L, sigma1]
    have hm : n ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have e := (L_rec n (by omega)).trans (sigma_rec n).symm
    rw [← add_sum_erase _ (fun k => P k * L (n-k)) hm,
      ← add_sum_erase _ (fun i => (sigma1 i : ℚ) * P (n-i)) hm,
      Nat.sub_self, P_zero, mul_one, show L 0 = 0 by simp [L], mul_zero, zero_add] at e
    suffices h : (∑ k ∈ (Icc 1 n).erase n, P k * L (n-k)) =
        ∑ i ∈ (Icc 1 n).erase n, (sigma1 i : ℚ) * P (n-i) by
      rw [h] at e
      exact add_right_cancel e
    refine sum_bij' (fun i _ => n-i) (fun i _ => n-i) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro i hi
      simp only [mem_erase, mem_Icc] at *
    · omega
    · omega
    · omega
    · omega
    · rw [ih _ (by omega), Nat.sub_sub_self hi.2.2, mul_comm]

theorem gs_eq (n : ℕ) : gsSum n = (n : ℚ)^3 * (sigma1 n : ℚ) := by
  rw [← L_eq_sigma, L, mul_sum, gsSum]
  refine sum_congr rfl fun p _ => ?_
  unfold W A P
  ring

-- Three hyperbolic planes give three row swaps of a diagonal matrix.
def flipPair : Equiv.Perm (Fin 7) :=
  Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5

def diag (n : ℕ) (i : Fin 7) : ℤ :=
  if i = 6 then -2 * ((n : ℤ) + 1) else 1

theorem gram_entry (n : ℕ) (i j : Fin 7) :
    gram n i j = if flipPair i = j then diag n i else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem gram_det (n : ℕ) : (gram n).det = 2 * ((n : ℤ) + 1) := by
  have eq : gram n = (Matrix.diagonal (diag n)).submatrix flipPair id := by
    ext i j
    rw [gram_entry, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
    have he : diag n (flipPair i) = diag n i := by fin_cases i <;> rfl
    rw [he]
  rw [eq, Matrix.det_permute, Matrix.det_diagonal, Fin.prod_univ_seven]
  simp [flipPair, Equiv.Perm.sign_swap, diag]
  <;> ring

theorem gram_symm (n : ℕ) : (gram n).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem quad_even (n : ℕ) (v : Fin 7 → ℤ) : 2 ∣ quadZ n v := by
  refine ⟨v 0 * v 1 + v 2 * v 3 + v 4 * v 5 - (n + 1 : ℤ) * v 6 ^ 2, ?_⟩
  simp [quadZ, Fin.sum_univ_seven, gram]
  ring

theorem quad_real (n : ℕ) (v : Fin 7 → ℝ) :
    quadR n v = 2 * (v 0 * v 1 + v 2 * v 3 + v 4 * v 5 - (n + 1 : ℝ) * v 6 ^ 2) := by
  simp [quadR, Fin.sum_univ_seven, gram]
  ring

def frame : Fin 7 → Fin 7 → ℝ :=
  ![![1,1,0,0,0,0,0], ![0,0,1,1,0,0,0], ![0,0,0,0,1,1,0],
    ![1,-1,0,0,0,0,0], ![0,0,1,-1,0,0,0], ![0,0,0,0,1,-1,0], ![0,0,0,0,0,0,1]]

theorem frame_indep : LinearIndependent ℝ frame := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  simp [Fin.sum_univ_seven, Pi.add_apply, frame] at h0 h1 h2 h3 h4 h5 h6
  fin_cases i <;> simp <;> linarith

theorem frame_pos (n : ℕ) (c : Fin 3 → ℝ) (h : ∃ i, c i ≠ 0) :
    0 < quadR n (∑ i : Fin 3, c i • frame ⟨i.val, by omega⟩) := by
  rw [quad_real, Fin.sum_univ_three]
  simp [frame]
  obtain ⟨i,hi⟩ := h
  fin_cases i <;> simp at hi <;> nlinarith [sq_pos_of_ne_zero hi,sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]

theorem frame_neg (n : ℕ) (c : Fin 4 → ℝ) (h : ∃ j, c j ≠ 0) :
    quadR n (∑ j : Fin 4, c j • frame ⟨j.val + 3, by omega⟩) < 0 := by
  rw [quad_real, Fin.sum_univ_four]
  simp [frame]
  have hn : 0 ≤ (n : ℝ) * c 3 ^ 2 := by positivity
  obtain ⟨i, hi⟩ := h
  fin_cases i <;> simp at hi <;>
    nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (c 0), sq_nonneg (c 1),
      sq_nonneg (c 2), sq_nonneg (c 3)]

-- Pairing against a permuted coordinate vector isolates one scaled coordinate.
theorem pairing (n : ℕ) (w : Fin 7 → ℚ) (v : Fin 7 → ℤ) :
    (∑ i, ∑ j, w i * (gram n i j : ℚ) * (v j : ℚ)) =
      ∑ i, w i * (diag n i : ℚ) * (v (flipPair i) : ℚ) := by
  simp [gram_entry, mul_ite, ite_mul]

theorem coord {n : ℕ} (w : dualLat n) (i : Fin 7) :
    ∃ z : ℤ, w.val i * (diag n i : ℚ) = z := by
  obtain ⟨z, hz⟩ := w.property (fun j => if j = flipPair i then 1 else 0)
  rw [pairing] at hz
  exact ⟨z, by simpa [mul_ite] using hz⟩

theorem last_int {n : ℕ} (w : dualLat n) :
    ∃ z : ℤ, w.val 6 * ((2 * (n+1) : ℕ) : ℚ) = z := by
  obtain ⟨z, hz⟩ := coord w 6
  refine ⟨-z, ?_⟩
  rw [Int.cast_neg, ← hz]
  simp [diag]
  <;> ring

-- Only the final coordinate can have a denominator. Record its numerator modulo 2(n+1).
def numerator (n : ℕ) : dualLat n →+ ℤ where
  toFun w := (last_int w).choose
  map_zero' := by
    apply Int.cast_injective (α := ℚ)
    rw [← (last_int (0 : dualLat n)).choose_spec]
    simp
  map_add' a b := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, ← (last_int a).choose_spec, ← (last_int b).choose_spec,
      ← (last_int (a+b)).choose_spec]
    simp [add_mul]

theorem numerator_spec {n : ℕ} (w : dualLat n) :
    (numerator n w : ℚ) = w.val 6 * ((2 * (n+1) : ℕ) : ℚ) :=
  (last_int w).choose_spec.symm

def residue (n : ℕ) : dualLat n →+ ZMod (2 * (n+1)) :=
  (Int.castAddHom _).comp (numerator n)

theorem residue_ker (n : ℕ) : stdLatInDual n = (residue n).ker := by
  ext w
  rw [AddMonoidHom.mem_ker]
  change (∀ i, ∃ z : ℤ, w.val i = (z : ℚ)) ↔
    (numerator n w : ZMod (2 * (n+1))) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hw
    obtain ⟨z,hz⟩ := hw 6
    refine ⟨z, Int.cast_injective (α := ℚ) ?_⟩
    rw [numerator_spec, hz, Int.cast_mul, Int.cast_natCast, mul_comm]
  · rintro ⟨z,hz⟩ i
    by_cases hi : i = 6
    · subst i
      refine ⟨z, mul_right_cancel₀ (show ((2 * (n+1) : ℕ) : ℚ) ≠ 0 by positivity) ?_⟩
      rw [← numerator_spec, hz, Int.cast_mul, Int.cast_natCast, mul_comm]
    · simpa [diag, hi] using coord w i

theorem residue_surj (n : ℕ) : Function.Surjective (residue n) := by
  intro x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  let w : Fin 7 → ℚ := fun i => if i = 6 then z / ((2 * (n+1) : ℕ) : ℚ) else 0
  have hw : w ∈ dualLat n := by
    intro v
    refine ⟨-(z * v (flipPair 6)), ?_⟩
    rw [pairing]
    simp [w, ite_mul]
    simp [diag]
    field_simp
    <;> simp
  refine ⟨⟨w, hw⟩, ?_⟩
  have he : numerator n ⟨w, hw⟩ = z := by
    apply Int.cast_injective (α := ℚ)
    rw [numerator_spec]
    exact div_mul_cancel₀ _ (by positivity)
  change (numerator n ⟨w,hw⟩ : ZMod (2 * (n+1))) = _
  rw [he]

theorem dual_equiv (n : ℕ) :
    Nonempty ((dualLat n) ⧸ (stdLatInDual n) ≃+ ZMod (2 * (n+1))) :=
  ⟨(QuotientAddGroup.quotientAddEquivOfEq (residue_ker n)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (residue_surj n))⟩

theorem rigid (a b : ℕ) (M : Matrix (Fin 7) (Fin 7) ℤ) (hu : IsUnit M.det)
    (he : M.transpose * gram a * M = gram b) : a = b := by
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, gram_det, gram_det] at h
  rcases Int.isUnit_iff.mp hu with hM | hM <;> rw [hM] at h <;> omega

end
end KummerCalc

open KummerCalc

theorem OMA.solution : type_of% @OMA.S_mo_82459.main := by
  refine ⟨?_, ?_, ?_, fun m _ => gs_eq m, ?_, ?_, ?_⟩
  · intro n _
    refine ⟨gram_symm n, quad_even n, gram_det n, ?_,
      ⟨frame, frame_indep, frame_pos n, frame_neg n⟩, dual_equiv n⟩
    rw [gram_det]
    positivity
  · rintro a b _ _ ⟨M, hu, he⟩
    exact rigid a b M hu he
  · intros
    omega
  · rw [gs_eq, show sigma1 2 = 3 by decide]
    norm_num
  · rw [gs_eq, show sigma1 3 = 4 by decide]
    norm_num
  · rw [gs_eq, show sigma1 4 = 7 by decide]
    norm_num
