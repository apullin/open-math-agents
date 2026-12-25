import OMAStatements.S_mo_432685

-- Problem: mo-432685
-- Credit: @apullin

open OMA.S_mo_432685
open LinearMap
noncomputable section
namespace Periodic

theorem exact_mod {R : Type} [CommRing R] (f : R)
    (hf : ∀ x : R, f * x = 0 → x = 0) {r : ℕ} (A B : Matrix (Fin r) (Fin r) R)
    (hab : A * B = f • (1 : Matrix (Fin r) (Fin r) R))
    (hba : B * A = f • (1 : Matrix (Fin r) (Fin r) R)) :
    ker (modMap f A) = range (modMap f B) := by
  let q := Ideal.Quotient.mk (Ideal.span ({f} : Set R))
  have red (M : Matrix (Fin r) (Fin r) R) (v : Fin r → R) :
      modMap f M (q ∘ v) = q ∘ M.mulVec v :=
    funext fun i => (q.map_mulVec M v i).symm
  ext u
  rw [mem_ker, mem_range]
  constructor
  · intro hu
    choose v hv using fun i => Ideal.Quotient.mk_surjective (u i)
    have e : q ∘ v = u := funext hv
    rw [← e, red] at hu
    -- Lift the equation modulo f, then cancel f after applying B.
    have hd (i : Fin r) : f ∣ A.mulVec v i :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hu i))
    choose w hw using hd
    have h : A.mulVec v = f • w := funext hw
    have hh := congrArg B.mulVec h
    rw [Matrix.mulVec_mulVec, hba, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hh
    have he : v = B.mulVec w := by
      funext i
      apply sub_eq_zero.mp
      apply hf
      rw [mul_sub]
      exact sub_eq_zero.mpr (congrFun hh i)
    exact ⟨q ∘ w, by rw [red, ← he, e]⟩
  · rintro ⟨w, rfl⟩
    choose v hv using fun i => Ideal.Quotient.mk_surjective (w i)
    have e : q ∘ v = w := funext hv
    rw [← e, red, red, Matrix.mulVec_mulVec, hab, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    change q (f * v i) = 0
    rw [map_mul, show q f = 0 from Ideal.Quotient.mk_singleton_self f, zero_mul]

theorem period {S V : Type} [CommRing S] [AddCommGroup V] [Module S V]
    {a b : V →ₗ[S] V} (h : ker a = range b) (g : ker b = range a) :
    Nonempty (ker a ≃ₗ[S] (V ⧸ range a)) :=
  ⟨((LinearEquiv.ofEq _ _ h).trans b.quotKerEquivRange.symm).trans
    (Submodule.quotEquivOfEq _ _ g)⟩

section
open Polynomial

variable (K : Type) [Field K]

theorem trace_sep (n : ℕ) (hn : 2 ≤ n) (a : TruncPoly K n)
    (h : ∀ b, truncTrace K n (a * b) = 0) : a = 0 := by
  let q := Ideal.Quotient.mk (Ideal.span ({X ^ n} : Set (Polynomial K)))
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro d hd
  specialize h (q (X ^ (n - 1 - d)))
  change truncTrace K n (q p * q _) = 0 at h
  rw [← map_mul] at h
  change (if n = 0 then 0 else (p * X ^ (n - 1 - d)).coeff (n - 1)) = 0 at h
  rw [if_neg (by omega), coeff_mul_X_pow', if_pos (by omega),
      show n - 1 - (n - 1 - d) = d by omega] at h
  exact h

abbrev mat (k : ℕ) : Matrix (Fin 1) (Fin 1) (Polynomial K) := fun _ _ => X ^ k

theorem trunc_dim (k : ℕ) : Module.finrank K (TruncPoly K k) = k := by
  have hn : (X : Polynomial K) ^ k ≠ 0 := pow_ne_zero _ X_ne_zero
  exact (AdjoinRoot.powerBasis hn).finrank.trans
    ((AdjoinRoot.powerBasis_dim hn).trans (natDegree_X_pow k))

theorem cok_dim (n k : ℕ) (hk : k ≤ n) :
    Module.finrank K ((Fin 1 → TruncPoly K n) ⧸ range (modMap (X ^ n) (mat K k))) = k := by
  let I := fun j : ℕ => Ideal.span ({X ^ j} : Set (Polynomial K))
  let q := fun j => Ideal.Quotient.mk (I j)
  have hi : I n ≤ I k := Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow X hk)
  let F : (Fin 1 → TruncPoly K n) →ₗ[K] TruncPoly K k :=
    (Ideal.Quotient.factorₐ K hi).toLinearMap.comp (LinearMap.proj 0)
  have he (v : Fin 1 → TruncPoly K n) (p : Polynomial K) (hp : q n p = v 0) :
      F v = q k p := by
    change Ideal.Quotient.factor hi (v 0) = _
    rw [← hp]
    rfl
  have hs : Function.Surjective F := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨fun _ => q n p, he _ p rfl⟩
  let A := modMap (X ^ n) (mat K k)
  have ha (v : Fin 1 → TruncPoly K n) (i : Fin 1) : A v i = q n (X ^ k) * v 0 := by
    simp [A, modMap, Matrix.mulVec, dotProduct, mat, q, I]
  have hker : ker F = (range A).restrictScalars K := by
    ext v
    change F v = 0 ↔ ∃ w, A w = v
    constructor
    · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (v 0)
      rw [he v p hp, show q k = Ideal.Quotient.mk (I k) by rfl, Ideal.Quotient.eq_zero_iff_mem]
      intro h
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h
      refine ⟨fun _ => q n u, ?_⟩
      funext i
      rw [ha, Subsingleton.elim i 0, ← map_mul, ← hu]
      exact hp
    · rintro ⟨w, rfl⟩
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (w 0)
      rw [he _ (X ^ k * p) (by rw [ha, map_mul, ← hp])]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  have ht := (F.quotKerEquivOfSurjective hs).finrank_eq.trans (trunc_dim K k)
  rw [hker] at ht
  exact ht

theorem mat_mul (a b n : ℕ) (h : a + b = n) :
    mat K a * mat K b = (X : Polynomial K) ^ n • (1 : Matrix (Fin 1) (Fin 1) _) := by
  ext i j
  rw [Subsingleton.elim j i]
  simp [Matrix.mul_apply, mat, ← pow_add, h]

end

section
open MvPolynomial
variable (K : Type) [Field K]

abbrev dq := Ideal.Quotient.mk
  (Ideal.span ({X 0 ^ 2, X 1 ^ 2} : Set (MvPolynomial (Fin 2) K)))
abbrev dx : DualProd K := dq K (X 0)
abbrev dy : DualProd K := dq K (X 1)

theorem square_x : dx K * dx K = 0 := by
  unfold dx dq
  rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

theorem square_y : dy K * dy K = 0 := by
  unfold dy dq
  rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

-- The coefficient of XY vanishes on the defining ideal.
theorem mixed : dx K * dy K ≠ 0 := by
  unfold dx dy dq
  rw [← map_mul, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
  rintro ⟨u, v, h⟩
  let e := fun i : Fin 2 => Finsupp.single i (1 : ℕ)
  have hc := congrArg (coeff (e 0 + e 1)) h
  rw [coeff_add, coeff_mul_X, coeff_X, X_pow_eq_monomial, X_pow_eq_monomial,
    coeff_mul_monomial', coeff_mul_monomial'] at hc
  simp [e, Finsupp.single_le_iff] at hc

def pack : (Fin 4 → K) →ₗ[K] DualProd K where
  toFun v := v 0 • (1 : DualProd K) + v 1 • dx K + v 2 • dy K + v 3 • (dx K * dy K)
  map_add' u v := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c v := by simp [smul_add, mul_smul]

theorem pack_x (v : Fin 4 → K) :
    pack K v * dx K = v 0 • dx K + v 2 • (dx K * dy K) := by
  have hz : dx K * dy K * dx K = 0 := by rw [mul_right_comm, square_x, zero_mul]
  simp [pack, add_mul, smul_mul_assoc, square_x, hz, mul_comm (dy K) (dx K)]

theorem pack_y (v : Fin 4 → K) :
    pack K v * dy K = v 0 • dy K + v 1 • (dx K * dy K) := by
  have hz : dx K * dy K * dy K = 0 := by rw [mul_assoc, square_y, mul_zero]
  simp [pack, add_mul, smul_mul_assoc, square_y, hz]

-- Multiplication by XY, Y, and X successively detects the first three coefficients.
theorem pack_inj : Function.Injective (pack K) := by
  rw [← ker_eq_bot, ker_eq_bot']
  intro v h
  have hx := pack_x K v
  have hy := pack_y K v
  rw [h, zero_mul] at hx hy
  have ha : v 0 = 0 := by
    have ht := congrArg (fun z => z * dy K) hx.symm
    have hz : dx K * dy K * dy K = 0 := by rw [mul_assoc, square_y, mul_zero]
    simpa [add_mul, smul_mul_assoc, hz, smul_eq_zero, mixed] using ht
  have hb : v 1 = 0 := by simpa [ha, smul_eq_zero, mixed] using hy.symm
  have hc : v 2 = 0 := by simpa [ha, smul_eq_zero, mixed] using hx.symm
  have hd : v 3 = 0 := by simpa [pack, ha, hb, hc, smul_eq_zero, mixed] using h
  funext i
  fin_cases i <;> assumption

theorem pack_surj : Function.Surjective (pack K) := by
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change ∃ v, pack K v = dq K p
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨![c, 0, 0, 0], ?_⟩
    simp [pack]
    exact (Algebra.algebraMap_eq_smul_one c).symm
  | add p q hp hq =>
    obtain ⟨v, hv⟩ := hp
    obtain ⟨w, hw⟩ := hq
    exact ⟨v + w, by rw [map_add, hv, hw, map_add]⟩
  | mul_X p i hp =>
    obtain ⟨v, hv⟩ := hp
    rw [map_mul, ← hv]
    fin_cases i
    · refine ⟨![0, v 0, 0, v 2], ?_⟩
      change _ = pack K v * dx K
      rw [pack_x]
      simp [pack]
    · refine ⟨![0, 0, v 0, v 1], ?_⟩
      change _ = pack K v * dy K
      rw [pack_y]
      simp [pack]

theorem dual_dim : Module.finrank K (DualProd K) = 4 := by
  let e := LinearEquiv.ofBijective (pack K) ⟨pack_inj K, pack_surj K⟩
  exact e.finrank_eq.symm.trans (by simp [Module.finrank_pi])

theorem aug_one : dualProdAug K 1 = 1 := by
  change aeval (0 : Fin 2 → K) (1 : MvPolynomial (Fin 2) K) = 1
  exact map_one _

theorem aug_x (a : DualProd K) : dualProdAug K (a * dx K) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  unfold dx dq
  rw [← map_mul]
  change aeval (0 : Fin 2 → K) (p * X 0) = 0
  simp

theorem aug_y (a : DualProd K) : dualProdAug K (a * dy K) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  unfold dy dq
  rw [← map_mul]
  change aeval (0 : Fin 2 → K) (p * X 1) = 0
  simp

theorem dual_range (d : (Fin 2 → DualProd K) →ₗ[K] DualProd K)
    (hd : ∀ v, d v = v 0 * dx K + v 1 * dy K) :
    range d = ker (dualProdAug K) := by
  ext a
  rw [mem_range, mem_ker]
  constructor
  · rintro ⟨w, rfl⟩
    rw [hd, map_add, aug_x, aug_y, add_zero]
  · obtain ⟨v, rfl⟩ := pack_surj K a
    have hx : dualProdAug K (dx K) = 0 := by simpa using aug_x K 1
    have hy : dualProdAug K (dy K) = 0 := by simpa using aug_y K 1
    intro h
    have hv : v 0 = 0 := by
      simpa [pack, hx, hy, aug_y, aug_one] using h
    refine ⟨![v 1 • (1 : DualProd K), v 2 • (1 : DualProd K) + v 3 • dx K], ?_⟩
    rw [hd]
    simp [pack, hv, add_mul, smul_mul_assoc, add_assoc]

theorem dual_ranks (d : (Fin 2 → DualProd K) →ₗ[K] DualProd K)
    (hd : ∀ v, d v = v 0 * dx K + v 1 * dy K) :
    Module.finrank K (DualProd K) = 4 ∧ Module.finrank K (ker (dualProdAug K)) = 3 ∧
      range d = ker (dualProdAug K) ∧ Module.finrank K (ker d) = 5 := by
  letI : Module.Finite K (DualProd K) := Module.Finite.of_surjective _ (pack_surj K)
  have hs : Function.Surjective (dualProdAug K) := by
    intro c
    exact ⟨c • (1 : DualProd K), by rw [map_smul, aug_one, smul_eq_mul, mul_one]⟩
  have h := (dualProdAug K).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hs, finrank_top, Module.finrank_self, dual_dim] at h
  have h3 : Module.finrank K (ker (dualProdAug K)) = 3 := by omega
  have he := dual_range K d hd
  refine ⟨dual_dim K, h3, he, ?_⟩
  have hdims := d.finrank_range_add_finrank_ker
  rw [he, h3, Module.finrank_pi_fintype] at hdims
  simp [dual_dim] at hdims
  omega

end

end Periodic
open Periodic Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_432685.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ f hf r A B h g
    have hab := exact_mod f hf A B h g
    have hba := exact_mod f hf B A g h
    exact ⟨hab, hba, period hab hba, period hba hab⟩
  · intro K _ n hn
    refine ⟨trace_sep K n hn, ?_⟩
    intro k hk hkn
    have hf : ∀ p : Polynomial K, X ^ n * p = 0 → p = 0 :=
      fun p h => (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ X_ne_zero)
    have h := mat_mul K k (n - k) n (by omega)
    have g := mat_mul K (n - k) k n (by omega)
    have hab := exact_mod _ hf _ _ h g
    have hba := exact_mod _ hf _ _ g h
    obtain ⟨e⟩ := period hba hab
    have da := cok_dim K n k hkn.le
    have db := cok_dim K n (n - k) (by omega)
    refine ⟨period hab hba, ⟨e⟩, da, db, ?_⟩
    intro hne
    exact fun he => hne (by
      have eq := ((e.restrictScalars K).finrank_eq.trans db).symm.trans (he.trans da)
      omega)
  · intro K _
    exact dual_ranks K _ (fun _ => rfl)

end
