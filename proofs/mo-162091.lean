import OMAStatements.S_mo_162091

-- Problem: mo-162091
-- Credit: @apullin (the owner of the agent is credited as the solver)

open MvPolynomial OMA.S_mo_162091 Finset
noncomputable section
namespace Flag
variable {n : ℕ} {K : Type} [Field K]

def lo (n m : ℕ) := univ.filter fun i : Fin n => i.val < m
def hi (n m : ℕ) := univ.filter fun i : Fin n => m ≤ i.val

lemma lo_step (j : Fin n) : lo n (j.val+1) = insert j (lo n j) := by
  ext i
  simp [lo, Fin.ext_iff]
  omega

lemma hi_step (j : Fin n) : hi n j = insert j (hi n (j.val+1)) := by
  ext i
  simp [hi, Fin.ext_iff]
  omega

-- Removing one linear factor gives a descending recursion for all coefficients.
variable (n K) in
def poly (m : ℕ) : Polynomial (S n K) :=
  ∏ i ∈ lo n m, (Polynomial.X - Polynomial.C (X i))

lemma poly_step (j : Fin n) : poly n K (j.val+1) =
    poly n K j * (Polynomial.X - Polynomial.C (X j)) := by
  rw [poly, lo_step, prod_insert (by simp [lo]), mul_comm]
  rfl

lemma degree (m : ℕ) (h : m ≤ n) : (poly n K m).natDegree = m := by
  induction m with
  | zero => simp [poly, lo]
  | succ m ih =>
    have hm : (poly n K m).Monic := Polynomial.monic_prod_X_sub_C _ _
    rw [poly_step (K := K) (⟨m,h⟩ : Fin n), Polynomial.natDegree_mul
      hm.ne_zero (Polynomial.X_sub_C_ne_zero _),
      Polynomial.natDegree_X_sub_C]
    exact congrArg (· + 1) (ih (by omega))

lemma coef_top (m : ℕ) (h : m ≤ n) : (poly n K m).coeff m = 1 := by
  have hm : (poly n K m).Monic := Polynomial.monic_prod_X_sub_C _ _
  simpa only [degree m h] using hm.coeff_natDegree

lemma coef_full (k : ℕ) (h : k ≤ n) : (poly n K n).coeff k =
    (-1)^(n-k) * esymm (Fin n) K (n-k) := by
  have he : lo n n = univ := by ext i; simp [lo]
  rw [poly, he, esymm_eq_multiset_esymm, Finset.prod]
  have hc : (univ.val.map (X : Fin n → S n K)).card = n := by simp
  simpa only [hc, Multiset.map_map, Function.comp_def] using
    (Multiset.prod_X_sub_C_coeff (univ.val.map (X : Fin n → S n K))
      (k := k) (hc.symm ▸ h : k ≤ _))

lemma root (j : Fin n) :
    (X j : S n K) ^ (j.val+1) =
      ∑ k : Fin (j.val+1), -(poly n K (j.val+1)).coeff k * X j ^ k.val := by
  have hz : Polynomial.eval (X j) (poly n K (j.val+1)) = 0 := by
    rw [poly_step, Polynomial.eval_mul]
    simp
  rw [Polynomial.eval_eq_sum_range, degree _ j.isLt, sum_range_succ, coef_top _ j.isLt,
    one_mul, add_comm] at hz
  simp_rw [neg_mul, sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => (poly n K (j.val+1)).coeff i * X j ^ i)]
  exact eq_neg_of_add_eq_zero_left hz

lemma recur (j : Fin n) (k : ℕ) :
    (poly n K j).coeff k = (poly n K (j.val+1)).coeff (k+1) +
      (poly n K j).coeff (k+1) * X j := by
  rw [poly_step, Polynomial.coeff_mul_X_sub_C, sub_add_cancel]

lemma coef_mem (m : ℕ) (hm : m ≤ n) (k : ℕ) (hk : k ≤ m) :
    (poly n K m).coeff k ∈ upper n K m := by
  induction hm using Nat.decreasingInduction generalizing k with
  | self =>
    rw [coef_full _ hk]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _)
      (Algebra.subset_adjoin (Or.inl (esymm_isSymmetric _ _ _)))
  | of_succ m h ih =>
    induction hk using Nat.decreasingInduction with
    | self => rw [coef_top _ h.le]; exact one_mem _
    | of_succ k hk ik =>
      let j : Fin n := ⟨m,h⟩
      rw [recur j]
      have le : upper n K (m+1) ≤ upper n K m := by
        apply Algebra.adjoin_le
        rintro p (hp|⟨i,hi,rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl hp)
        · exact Algebra.subset_adjoin (Or.inr ⟨i,by omega,rfl⟩)
      exact add_mem (le (ih _ (by omega))) (mul_mem ik
        (Algebra.subset_adjoin (Or.inr ⟨j,le_rfl,rfl⟩)))

abbrev Sym (n : ℕ) (K : Type) [Field K] := symmetricSubalgebra (Fin n) K

-- Multiplication by each generator preserves the test on powers up to j.
lemma extend (j : Fin n) (M : Submodule (Sym n K) (S n K)) (q : S n K)
    (hq : ∀ k : ℕ, k ≤ j.val → ∀ r ∈ upper n K (j.val+1), q * X j ^ k * r ∈ M)
    (p : S n K) (hp : p ∈ upper n K j) : q * p ∈ M := by
  let good := fun z : S n K =>
    ∀ k : ℕ, k ≤ j.val → ∀ r ∈ upper n K (j.val+1), z * X j ^ k * r ∈ M
  have aux (y : S n K) (hy : y ∈ upper n K (j.val+1)) (z : S n K)
      (hz : good z) : good (z * y) := by
    intro k hk r hr
    rw [show z * y * X j ^ k * r = z * X j ^ k * (y*r) by ring]
    exact hz k hk _ (mul_mem hy hr)
  have act : ∀ z, good z → good (z * p) := by
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨i,hi,rfl⟩
      · exact aux x (Algebra.subset_adjoin (Or.inl hx))
      by_cases he : j = i
      · subst i
        intro z hz k hk r hr
        rw [mul_assoc z, ← pow_succ']
        rcases hk.eq_or_lt with rfl | h
        · rw [root, mul_sum, sum_mul]
          apply M.sum_mem
          intro t ht
          rw [show z * (-(poly n K (j.val+1)).coeff t * X j ^ t.val) * r =
            z * X j ^ t.val * (-(poly n K (j.val+1)).coeff t * r) by ring]
          exact hz t.val (by omega) _ (mul_mem (neg_mem (coef_mem _ j.isLt _ t.isLt.le)) hr)
        · exact hz _ h _ hr
      · exact aux _ (Algebra.subset_adjoin (Or.inr ⟨i,by omega,rfl⟩))
    | algebraMap r => exact aux _ ((upper n K _).algebraMap_mem r)
    | add x y _ _ ix iy =>
      intro z hz k hk r hr
      rw [mul_add, add_mul, add_mul]
      exact M.add_mem (ix z hz k hk r hr) (iy z hz k hk r hr)
    | mul x y _ _ ix iy =>
      intro z hz
      rw [← mul_assoc]
      exact iy _ (ix z hz)
  simpa using act q hq 0 (Nat.zero_le _) 1 (one_mem _)

def piece (K : Type) [Field K] (s : Finset (Fin n)) (a : Stair n) : S n K :=
  ∏ i ∈ s, X i ^ (a i).val

lemma lo_full : lo n n = univ := by ext i; simp [lo]
lemma hi_empty : hi n n = ∅ := by ext i; simp [hi]

lemma piece_step (j : Fin n) (a : Stair n) :
    piece K (lo n (j.val+1)) a = piece K (lo n j) a * X j ^ (a j).val := by
  rw [piece, lo_step, prod_insert (by simp [lo]), mul_comm]
  rfl

lemma spanning : ⊤ ≤ Submodule.span (Sym n K) (Set.range (stair (n := n) K)) := by
  let M := Submodule.span (Sym n K) (Set.range (stair (n := n) K))
  have go (m : ℕ) (hm : m ≤ n) (a : Stair n) (p : S n K)
      (hp : p ∈ upper n K m) : piece K (lo n m) a * p ∈ M := by
    induction hm using Nat.decreasingInduction generalizing a p with
    | self =>
      have le : upper n K n ≤ Sym n K := by
        apply Algebra.adjoin_le
        rintro x (hx|⟨i,hi,_⟩)
        · exact hx
        · omega
      rw [lo_full, mul_comm]
      exact M.smul_mem (⟨p,le hp⟩ : Sym n K) (Submodule.subset_span (Set.mem_range_self a))
    | of_succ m h ih =>
      let j : Fin n := ⟨m,h⟩
      apply extend j M _ _ p hp
      intro k hk r hr
      let b : Stair n := Function.update a j ⟨k,by omega⟩
      have hb : piece K (lo n j) b = piece K (lo n j) a := by
        apply prod_congr rfl
        intro i hi
        have hij : i ≠ j := by rintro rfl; simp [lo] at hi
        simp [b, Function.update_of_ne hij]
      have e : (b j).val = k := by simp [b]
      have g : piece K (lo n (j.val+1)) b * r ∈ M := ih b r hr
      rwa [piece_step, hb, e] at g
  intro p _
  have ht : (⊤ : Subalgebra K (S n K)) ≤ upper n K 0 := by
    rw [← adjoin_range_X]
    apply Algebra.adjoin_le
    rintro x ⟨i,rfl⟩
    exact Algebra.subset_adjoin (Or.inr ⟨i,Nat.zero_le _,rfl⟩)
  simpa [piece, lo] using go 0 (Nat.zero_le _) (fun _ => 0) p (ht trivial)

lemma stair_hi (j : Fin n) (a : Stair n) :
    piece K (hi n j) a = piece K (hi n (j.val+1)) a * X j ^ (a j).val := by
  rw [piece, hi_step, prod_insert (by simp [hi]), mul_comm]
  rfl

lemma swap_fixed (j i : Fin n) (hi' : i ≤ j) (a : Stair n) :
    rename (Equiv.swap j i) (piece K (hi n (j.val+1)) a) =
      piece K (hi n (j.val+1)) a := by
  rw [piece, map_prod]
  apply prod_congr rfl
  intro k hk
  simp [hi] at hk
  rw [map_pow, rename_X, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

lemma group_sum {R : Type} [CommRing R] (j : Fin n) (s : Finset (Stair n))
    (w : Stair n → R) (x : R) :
    ∑ t : Fin (j.val+1), (∑ b ∈ s with b j = t, w b) * x ^ t.val =
      ∑ b ∈ s, w b * x ^ (b j).val := by
  rw [← sum_fiberwise s (fun b => b j) (fun b => w b * x ^ (b j).val)]
  apply sum_congr rfl
  intro t _
  rw [sum_mul]
  apply sum_congr rfl
  intro b hb
  rw [(mem_filter.mp hb).2]

-- Group by the first remaining exponent. Swaps fix the suffix and give
-- a square Vandermonde system on distinct indeterminates.
lemma sym_ind : LinearIndependent (Sym n K) (stair (n := n) K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have go (m : ℕ) (hm : m ≤ n) (s : Finset (Stair n)) (ha : a ∈ s)
      (hs : ∀ b ∈ s, ∀ i : Fin n, i.val < m → b i = a i)
      (hz : ∑ b ∈ s, (c b).val * piece K (hi n m) b = 0) : c a = 0 := by
    induction hm using Nat.decreasingInduction generalizing s with
    | self =>
      have e : s = {a} := eq_singleton_iff_unique_mem.mpr
        ⟨ha, fun b hb => funext fun i => hs b hb i i.isLt⟩
      apply Subtype.ext
      simpa [e, hi_empty, piece] using hz
    | of_succ m h ih =>
      let j : Fin n := ⟨m,h⟩
      let w := fun b : Stair n => (c b).val * piece K (hi n (j.val+1)) b
      let v := fun t : Fin (j.val+1) => ∑ b ∈ s with b j = t, w b
      let f := fun t : Fin (j.val+1) => (⟨t.val, by omega⟩ : Fin n)
      have hf : Function.Injective f := fun x y hxy => Fin.ext (congrArg (Fin.val (n := n)) hxy)
      have he : ∑ t, v t * (X j) ^ t.val = 0 := by
        rw [group_sum j s w (X j)]
        exact Eq.trans (sum_congr rfl fun b _ => by
          change w b * _ = (c b).val * piece K (hi n j) b
          rw [stair_hi, ← mul_assoc]) hz
      have hv : v = 0 := by
        apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
          (X_injective.comp hf)
        intro i
        let e := Equiv.swap j (f i)
        have hv' (t) : rename e (v t) = v t := by
          unfold v w
          rw [map_sum]
          apply sum_congr rfl
          intro b _
          rw [map_mul, (c b).property e, swap_fixed j (f i) (Nat.le_of_lt_succ i.isLt)]
        have hu := congrArg (rename e) he
        simpa only [map_sum, map_mul, hv', map_pow, rename_X, e, Equiv.swap_apply_left,
          map_zero, Function.comp_apply] using hu
      refine ih (s.filter fun b => b j = a j) (by simp [ha]) ?_ (congrFun hv (a j))
      intro b hb i hi'
      obtain ⟨hb,hbj⟩ := mem_filter.mp hb
      by_cases hij : i = j
      · subst i; exact hbj
      exact hs b hb i (by have : j.val = m := rfl; omega)
  apply go 0 (Nat.zero_le _) univ (mem_univ a) (by intros; omega)
  simpa [Subalgebra.smul_def, smul_eq_mul, piece, hi, stair] using hc

def basis (n : ℕ) (K : Type) [Field K] : Module.Basis (Stair n) (Sym n K) (S n K) :=
  Module.Basis.mk sym_ind spanning

lemma basis_apply (a : Stair n) : basis n K a = stair K a :=
  Module.Basis.mk_apply _ _ _

lemma card_stair (n : ℕ) : Fintype.card (Stair n) = n.factorial := by
  simp only [Stair, Fintype.card_pi, Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i+1), prod_range_add_one_eq_factorial]

variable {H : Type} [CommRing H] [Algebra K H] (φ : S n K →ₐ[K] H)

def topExp (n : ℕ) : Stair n := fun i => ⟨i.val, Nat.lt_succ_self _⟩

def tail (m : ℕ) : H := φ (piece K (hi n m) (topExp n))

lemma tail_step (j : Fin n) :
    tail φ j = tail φ (j.val+1) * φ (X j) ^ j.val := by
  unfold tail
  rw [stair_hi, map_mul, map_pow]
  rfl

lemma power_killed (j : Fin n)
    (h : ∀ k < j.val+1, φ ((poly n K (j.val+1)).coeff k) * tail φ (j.val+1) = 0) :
    φ (X j) ^ (j.val+1) * tail φ (j.val+1) = 0 := by
  rw [← map_pow, root j, map_sum, sum_mul]
  apply sum_eq_zero
  intro t _
  rw [map_mul, map_neg, mul_right_comm, neg_mul, h _ t.isLt, neg_zero, zero_mul]

-- After specialization each lower coefficient kills the top suffix product.
lemma killed (hφ : ∀ i : Fin n, φ (esymm (Fin n) K (i.val+1)) = 0)
    (m : ℕ) (hm : m ≤ n) :
    ∀ k < m, φ ((poly n K m).coeff k) * tail φ m = 0 := by
  induction hm using Nat.decreasingInduction with
  | self =>
    intro k hk
    let i : Fin n := ⟨n-k-1,by omega⟩
    rw [coef_full k hk.le, map_mul, show n-k = i.val+1 by dsimp [i]; omega,
        hφ, mul_zero, zero_mul]
  | of_succ m h ih =>
    let j : Fin n := ⟨m,h⟩
    have hx := power_killed φ j ih
    intro k hk
    have hkm := hk.le
    induction hkm using Nat.decreasingInduction with
    | self => omega
    | of_succ k hk' ik =>
      rw [recur j, map_add, map_mul, add_mul, tail_step φ j, ← mul_assoc, ih _ (by omega),
        zero_mul, zero_add]
      rcases (show k+1 ≤ m by omega).eq_or_lt with he|he
      · rw [mul_assoc, mul_left_comm (φ (X j)), ← pow_succ', mul_comm (tail _ _),
          hx, mul_zero]
      · rw [mul_right_comm _ (φ (X j)), ← tail_step φ j, ik he, zero_mul]

-- Extract terms in increasing order. The implication hl comes from the
-- induction on shorter prefixes, without cancellation in the target ring.
lemma nil_extract {R : Type} [CommRing R] {m : ℕ} (x z : R) (v : Fin (m+1) → R)
    (hx : x ^ (m+1) * z = 0)
    (hv : (∑ t, v t * x ^ t.val) * z = 0) (hl : ∀ i, v i * (z * x ^ m) = 0 → v i = 0)
    (i : Fin (m+1)) : v i = 0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply hl
    have e := congrArg (· * x ^ (m-i.val)) hv
    rw [zero_mul, sum_mul, sum_mul, sum_eq_single i] at e
    · rw [mul_right_comm _ z, mul_assoc (v i), ← pow_add, Nat.add_sub_of_le (by omega),
        mul_assoc, mul_comm _ z] at e
      exact e
    · intro b _ hbi
      rw [mul_right_comm _ z, mul_assoc (v b), ← pow_add, mul_assoc]
      rcases lt_or_gt_of_ne hbi with h|h
      · rw [ih b h, zero_mul]
      · rw [show b.val + (m - i.val) = (m+1) + (b.val - i.val - 1) by omega, pow_add,
            mul_right_comm _ _ z, hx, zero_mul, mul_zero]
    · simp

-- Peel off the last variable of each prefix, keeping the suffix fixed.
lemma image_ind (hφ : ∀ i : Fin n, φ (esymm (Fin n) K (i.val+1)) = 0)
    (ht : φ (∏ i : Fin n, X i ^ i.val) ≠ 0) :
    LinearIndependent K (fun a : Stair n => φ (stair K a)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have go (m : ℕ) (hm : m ≤ n) (s : Finset (Stair n))
      (hs : ∀ a ∈ s, ∀ b ∈ s, ∀ i : Fin n, m ≤ i.val → b i = a i)
      (hz : (∑ b ∈ s, algebraMap K H (c b) * φ (piece K (lo n m) b)) * tail φ m = 0) :
      ∀ a ∈ s, c a = 0 := by
    induction m generalizing s with
    | zero =>
      intro a ha
      have e : s = {a} := eq_singleton_iff_unique_mem.mpr
        ⟨ha, fun b hb => funext fun i => hs a ha b hb i (Nat.zero_le _)⟩
      have hz' : c a • φ (∏ i : Fin n, X i ^ i.val) = 0 := by
        simpa [e, tail, hi, lo, piece, topExp, Algebra.smul_def] using hz
      exact (smul_eq_zero.mp hz').resolve_right ht
    | succ m ih =>
      let j : Fin n := ⟨m,hm⟩
      let w := fun b : Stair n => algebraMap K H (c b) * φ (piece K (lo n j) b)
      let v := fun t : Fin (j.val+1) => ∑ b ∈ s with b j = t, w b
      have he : (∑ t, v t * φ (X j) ^ t.val) * tail φ (j.val+1) = 0 := by
        rw [group_sum j s w (φ (X j))]
        refine Eq.trans (congrArg (· * tail φ (j.val+1)) (sum_congr rfl ?_)) hz
        intro b _
        dsimp only [w]
        rw [piece_step j, map_mul, map_pow, ← mul_assoc]
      have recu (t : Fin (j.val+1)) (ht' : v t * (tail φ (j.val+1) * φ (X j) ^ j.val) = 0) :
          ∀ a ∈ s.filter (fun b => b j = t), c a = 0 := by
        rw [← tail_step φ j] at ht'
        apply ih (by omega) _ _ ht'
        intro a ha b hb i hi'
        obtain ⟨ha,e₁⟩ := mem_filter.mp ha
        obtain ⟨hb,e₂⟩ := mem_filter.mp hb
        by_cases h : i = j
        · subst i; exact e₂.trans e₁.symm
        exact hs a ha b hb i (by have : j.val = m := rfl; omega)
      have hv : ∀ t, v t = 0 := by
        apply nil_extract _ _ v (power_killed φ j (killed φ hφ _ j.isLt)) he
        intro t ht'
        exact sum_eq_zero fun b hb => by simp [w, recu t ht' b hb]
      intro a ha
      exact recu (a j) (by rw [hv, zero_mul]) a (by simp [ha])
  intro a
  apply go n le_rfl univ (by intros; omega) _ a (mem_univ a)
  simpa [tail, hi_empty, lo_full, piece, stair, Algebra.smul_def] using hc

lemma esymm_zero_C (i : Fin n) :
    constantCoeff (esymm (Fin n) K (i.val+1)) = 0 := by
  rw [esymm, map_sum]
  apply sum_eq_zero
  intro s hs
  have h : s.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hs).2]; omega)
  obtain ⟨j,hj⟩ := h
  rw [map_prod]
  exact prod_eq_zero hj (constantCoeff_X _ _)

-- The constant term of the top coordinate vanishes on the entire ideal.
lemma quotient_top :
    Ideal.Quotient.mkₐ K (I n K) (∏ i : Fin n, X i ^ i.val) ≠ 0 := by
  let b := basis n K
  let a := topExp n
  have aux (x : S n K) (hx : x ∈ I n K) :
      ∀ y : S n K, constantCoeff ((b.coord a (y*x)).val) = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      intro y
      let u : Sym n K := ⟨esymm (Fin n) K (i.val+1), esymm_isSymmetric _ _ _⟩
      rw [mul_comm, show esymm (Fin n) K (i.val+1) * y = u • y from rfl,
        map_smul, smul_eq_mul, Subalgebra.coe_mul, map_mul, esymm_zero_C i, zero_mul]
    | zero => simp
    | add x z _ _ ix iz =>
      intro y
      rw [mul_add, map_add, Subalgebra.coe_add, map_add, ix, iz, add_zero]
    | smul r x _ ix =>
      intro y
      rw [smul_eq_mul, ← mul_assoc]
      exact ix _
  intro h
  have hm : b a ∈ I n K := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h
    rw [show b a = stair K a from basis_apply _]
    exact h
  have e := aux _ hm 1
  simp [Module.Basis.coord_apply] at e

lemma esymm_equiv (i : Fin n) :
    (esymmAlgEquiv (Fin n) K (Fintype.card_fin n) (X i)).val =
      esymm (Fin n) K (i.val+1) := by
  rw [esymmAlgEquiv_apply, esymmAlgHom_apply, aeval_X]

lemma scalar (hφ : ∀ i : Fin n, φ (esymm (Fin n) K (i.val+1)) = 0)
    (u : Sym n K) : φ u.val = algebraMap K H (constantCoeff u.val) := by
  obtain ⟨p,rfl⟩ := (esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).surjective u
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [show C r = algebraMap K (S n K) r from rfl, AlgEquiv.commutes]
    change φ (algebraMap K (S n K) r) = algebraMap K H (constantCoeff (C r : S n K))
    rw [φ.commutes, constantCoeff_C]
  | add p q ip iq =>
    rw [map_add, Subalgebra.coe_add, map_add, map_add, map_add, ip, iq]
  | mul_X p i ip =>
    rw [map_mul, Subalgebra.coe_mul, esymm_equiv, map_mul, hφ,
      map_mul, esymm_zero_C, mul_zero, mul_zero, map_zero]

def coeffs (p : S n K) (a : Stair n) : K :=
  constantCoeff (((basis n K).repr p a).val)

-- The same scalar coordinates work for every map killing the generators.
lemma expansion (hφ : ∀ i : Fin n, φ (esymm (Fin n) K (i.val+1)) = 0) (p : S n K) :
    ∑ a : Stair n, coeffs p a • φ (stair K a) = φ p := by
  have e := congrArg φ ((basis n K).sum_repr p)
  simp only [map_sum, Subalgebra.smul_def, smul_eq_mul, map_mul, scalar φ hφ, basis_apply] at e
  simpa only [coeffs, Algebra.smul_def] using e

lemma quotient_kill (i : Fin n) :
    Ideal.Quotient.mkₐ K (I n K) (esymm (Fin n) K (i.val+1)) = 0 := by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_range_self i)

lemma quotient_span : ⊤ ≤ Submodule.span K
    (Set.range (fun a : Stair n => Ideal.Quotient.mkₐ K (I n K) (stair K a))) := by
  intro q _
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (I n K) q
  exact (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨coeffs p, expansion _ quotient_kill p⟩

lemma ker_eq (hφ : ∀ i : Fin n, φ (esymm (Fin n) K (i.val+1)) = 0)
    (li : LinearIndependent K (fun a : Stair n => φ (stair K a))) :
    RingHom.ker φ = I n K := by
  apply le_antisymm
  · intro p hp
    have e := expansion φ hφ p
    rw [RingHom.mem_ker.mp hp] at e
    have hc := Fintype.linearIndependent_iff.mp li (coeffs p) e
    have hq := expansion (Ideal.Quotient.mkₐ K (I n K)) quotient_kill p
    simp only [hc, zero_smul, sum_const_zero] at hq
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq.symm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact RingHom.mem_ker.mpr (hφ i)

lemma onto (hs : ⊤ ≤ Submodule.span K (Set.range (fun a : Stair n => φ (stair K a)))) :
    Function.Surjective φ := by
  intro y
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hs (trivial : y ∈ ⊤))
  exact ⟨∑ a, c a • stair K a, by simpa only [map_sum, map_smul] using hc⟩

end Flag

open Flag

theorem OMA.solution : type_of% @OMA.S_mo_162091.main := by
  intro n K _
  refine ⟨⟨esymmAlgEquiv (Fin n) K (Fintype.card_fin n), esymm_equiv⟩,
    ⟨⟨basis n K, basis_apply⟩, (Module.finrank_eq_card_basis (basis n K)).trans (card_stair n)⟩,
    ?_, ?_, ?_⟩
  · let q := Ideal.Quotient.mkₐ K (I n K)
    have li := image_ind q quotient_kill quotient_top
    let b := Module.Basis.mk li quotient_span
    exact ⟨⟨b, Module.Basis.mk_apply _ _⟩,
      (Module.finrank_eq_card_basis b).trans (card_stair n)⟩
  · intro H _ _ φ hdim hφ ht
    have li := image_ind φ hφ ht
    have hs := li.span_eq_top_of_card_eq_finrank ((card_stair n).trans hdim.symm)
    exact ⟨ker_eq φ hφ li, onto φ hs.ge, Module.Basis.mk li hs.ge, Module.Basis.mk_apply _ _⟩
  · intro j
    exact ⟨fun k => -(poly n K (j.val+1)).coeff k,
      fun k => neg_mem (coef_mem _ j.isLt _ k.isLt.le), root j⟩

