import OMAStatements.S_mo_480131

-- Problem: mo-480131
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_480131 LaurentPolynomial
noncomputable section
namespace CircleModes

lemma pind {M : P → Prop} (f : P) (t : ∀ n, M (T n))
    (add : ∀ a b, M a → M b → M (a+b))
    (smul : ∀ (c : ℂ) a, M a → M (c • a)) : M f := by
  refine LaurentPolynomial.induction_on' f add ?_
  intro n a
  simpa [Algebra.smul_def] using smul a _ (t n)

lemma dzT (n : ℤ) : dz (T n) = (n : ℂ) • T (n-1) := by
  unfold dz
  rw [LinearMap.comp_apply]
  change Finsupp.lsum ℂ _ (Finsupp.single n (1:ℂ)) = _
  simp

lemma hardyT (n : ℤ) : hardy (T n) = if 0 ≤ n then T n else 0 := by
  unfold hardy
  rw [LinearMap.comp_apply]
  change Finsupp.lsum ℂ _ (Finsupp.single n (1:ℂ)) = _
  simp

-- On Laurent monomials the Leibniz rule reduces to additivity of the exponent.
def d : Witt := Derivation.mk' dz (by
  intro a b
  change dz (a*b) = a * dz b + b * dz a
  induction a using pind with
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul, mul_add]; abel
  | smul c a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc,
                       mul_smul_comm, smul_add]
  | t m =>
    induction b using pind with
    | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, add_mul, mul_add]; abel
    | smul c a ha => rw [mul_smul_comm, map_smul, ha, map_smul, smul_mul_assoc,
                         mul_smul_comm, smul_add]
    | t n =>
      rw [← T_add, dzT, dzT, dzT, mul_smul_comm, mul_smul_comm, ← T_add, ← T_add,
          show m+(n-1) = m+n-1 by omega, show n+(m-1) = m+n-1 by omega,
          ← add_smul, Int.cast_add, add_comm (m:ℂ)])

def L (m : ℤ) : Witt := (T (m+1) : P) • d

lemma LT (m k : ℤ) : L m (T k) = (k:ℂ) • T (m+k) := by
  change T (m+1) * dz (T k) = _
  rw [dzT, mul_smul_comm, ← T_add, show m+1+(k-1) = m+k by omega]

lemma Lz (m : ℤ) : L m (T 1) = T (m+1) := by simp [LT]

-- For negative exponents, cancel the unit T 1 after applying the Leibniz rule.
lemma wext {D E : Witt} (h : D (T 1) = E (T 1)) : D = E := by
  apply Derivation.ext
  intro a
  induction a using pind with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul c a ha =>
    change D.toLinearMap (c • a) = E.toLinearMap (c • a)
    rw [map_smul, map_smul]
    exact congrArg (c • ·) ha
  | t n =>
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih => rw [T_add, D.leibniz, E.leibniz, ih, h]
    | pred i ih =>
      have u : T (-(i:ℤ)) = (T 1 : P) * T (-↑i-1) := by
        rw [← T_add, show 1+(-(i:ℤ)-1) = -↑i by omega]
      rw [u, D.leibniz, E.leibniz, h] at ih
      exact (isUnit_T 1).mul_left_cancel (add_right_cancel ih)

lemma wind {M : Witt → Prop} (D : Witt) (l : ∀ n, M (L n))
    (add : ∀ a b, M a → M b → M (a+b))
    (smul : ∀ (c : ℂ) a, M a → M (c • a)) : M D := by
  have aux : ∀ a : P, ∃ E : Witt, E (T 1) = a ∧ M E := by
    intro a
    induction a using pind with
    | t n => exact ⟨L (n-1), by simp [Lz], l _⟩
    | add a b ha hb =>
      obtain ⟨A,rfl,hA⟩ := ha
      obtain ⟨B,rfl,hB⟩ := hb
      exact ⟨A+B,rfl,add _ _ hA hB⟩
    | smul c a ha =>
      obtain ⟨A,rfl,hA⟩ := ha
      exact ⟨c • A,rfl,smul _ _ hA⟩
  obtain ⟨E,hE,mE⟩ := aux (D (T 1))
  exact wext hE ▸ mE

lemma bracket (m n : ℤ) : ⁅L m, L n⁆ = ((n:ℂ)-m) • L (m+n) := by
  apply wext
  rw [Derivation.commutator_apply, Lz, Lz, LT, LT, Derivation.smul_apply, Lz,
      ← add_assoc, ← add_assoc, add_comm n m, ← sub_smul]
  push_cast
  ring_nf

def a (j m k : ℤ) : ℂ := k + (j:ℂ) * (m+1 : ℂ)
def b (j m k : ℤ) : ℂ := if 0 ≤ m+k then a j m k else 0

lemma toeT (j m k : ℤ) : toeplitz j (L m) (T k) = b j m k • T (m+k) := by
  unfold toeplitz density
  rw [LT, Lz, dzT, add_sub_cancel_right, smul_mul_assoc, ← T_add, smul_smul,
    ← add_smul, map_smul, hardyT]
  simp only [b, a, Int.cast_add, Int.cast_one]
  split <;> simp

lemma toe_add (j : ℤ) (D E : Witt) (f : P) :
    toeplitz j (D+E) f = toeplitz j D f + toeplitz j E f := by
  simp only [toeplitz, density, Derivation.add_apply, map_add, add_mul, smul_add]
  abel

lemma toe_smul (j : ℤ) (c : ℂ) (D : Witt) (f : P) :
    toeplitz j (c • D) f = c • toeplitz j D f := by
  simp only [toeplitz, density, Derivation.smul_apply, map_smul, smul_mul_assoc]
  rw [smul_comm (j:ℂ), ← smul_add, map_smul]

lemma toe_add' (j : ℤ) (D : Witt) (f g : P) :
    toeplitz j D (f+g) = toeplitz j D f + toeplitz j D g := by
  simp only [toeplitz, density, map_add, mul_add, smul_add]
  abel

lemma toe_smul' (j : ℤ) (c : ℂ) (D : Witt) (f : P) :
    toeplitz j D (c • f) = c • toeplitz j D f := by
  simp only [toeplitz, density, Derivation.map_smul, mul_smul_comm]
  rw [smul_comm (j:ℂ), ← smul_add, map_smul]

-- Keep the diagonal as a sequence until finite support has been established.
def diag (j : ℤ) (D E : Witt) (k : ℕ) : ℂ :=
  (toeplitz j ⁅D, E⁆ (T k) -
    (toeplitz j D (toeplitz j E (T k)) - toeplitz j E (toeplitz j D (T k)))).coeff (k : ℤ)

lemma diag_add (j : ℤ) (D E F : Witt) :
    diag j (D+E) F = diag j D F + diag j E F := by
  funext k
  simp only [diag, add_lie D E F, toe_add, toe_add', AddMonoidAlgebra.coeff_sub,
             AddMonoidAlgebra.coeff_add, Finsupp.sub_apply, Finsupp.add_apply, Pi.add_apply]
  abel

lemma diag_smul (j : ℤ) (c : ℂ) (D E : Witt) :
    diag j (c • D) E = c • diag j D E := by
  funext k
  simp only [diag, smul_lie c D E, toe_smul, toe_smul', ← smul_sub, AddMonoidAlgebra.coeff_smul,
             Finsupp.smul_apply, Pi.smul_apply]

lemma diag_swap (j : ℤ) (D E : Witt) : diag j D E = -diag j E D := by
  funext k
  have h : ⁅D,E⁆ = (-1:ℂ) • ⁅E,D⁆ := (lie_skew D E).symm.trans (neg_one_smul ℂ ⁅E,D⁆).symm
  simp only [diag, h, toe_smul, neg_one_smul, Pi.neg_apply, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
  abel

lemma diag_mode (j m n : ℤ) (k : ℕ) :
    diag j (L m) (L n) k =
      (if m+n = 0 then
        ((n:ℂ)-m)*b j (m+n) k - (b j n k * b j m (n+k) - b j m k * b j n (m+k))
       else 0) := by
  simp only [diag, bracket, toe_smul, toeT, toe_smul', AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    T_apply, ← add_assoc, add_comm n m]
  by_cases h : m+n = 0
  · simp [h]
  · simp [h, show m+n+k ≠ (k:ℤ) by omega]

def factor (j : ℤ) : ℂ := 6 * (j : ℂ)^2 - 6 * j + 1
def cubic (m : ℤ) : ℂ := ((m:ℂ) - (m:ℂ)^3)/6

-- Only the path through the discarded negative powers contributes.
lemma diag_pos (j : ℤ) (m k : ℕ) :
    diag j (L m) (L (-↑m)) k = if k < m then
      a j (-↑m) k * a j m (-↑m+k) else 0 := by
  rw [diag_mode, if_pos (add_neg_cancel _)]
  unfold b
  split_ifs <;> first | omega | (unfold a; push_cast; ring)

-- Sum the quadratic with a variable endpoint r, holding the mode m fixed.
lemma sum_cross (j : ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range m, a j (-↑m) k * a j m (-↑m+k)) = factor j * cubic m := by
  suffices h : ∀ r : ℕ, (∑ k ∈ Finset.range r, a j (-↑m) k * a j m (-↑m+k)) =
      (r:ℂ)*(r-1)*(2*r-1)/6 + (2*(j:ℂ)-m)*r*(r-1)/2 +
        r * (j:ℂ)*(1-m)*((j:ℂ)*(1+m)-m) by
    rw [h]
    unfold factor cubic
    push_cast
    ring
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    unfold a
    push_cast
    ring

lemma modes_pos (j : ℤ) (m : ℕ) :
    Function.HasFiniteSupport (diag j (L m) (L (-↑m))) ∧
    quillen j (L m) (L (-↑m)) = factor j * cubic m := by
  have h : Function.support (diag j (L m) (L (-↑m))) ⊆ ↑(Finset.range m) := by
    intro k hk
    simp only [Function.mem_support, diag_pos] at hk
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hn
    simp [hn] at hk
  refine ⟨(Finset.finite_toSet _).subset h, ?_⟩
  change (∑ᶠ k, diag j (L m) (L (-↑m)) k) = _
  rw [finsum_eq_sum_of_support_subset _ h, ← sum_cross]
  exact Finset.sum_congr rfl fun k hk => (diag_pos j m k).trans (if_pos (Finset.mem_range.mp hk))

lemma modes (j m n : ℤ) : Function.HasFiniteSupport (diag j (L m) (L n)) ∧
    quillen j (L m) (L n) = if m+n = 0 then factor j * cubic m else 0 := by
  change _ ∧ (∑ᶠ k, diag j (L m) (L n) k) = _
  by_cases h : m+n = 0
  · rw [if_pos h]
    by_cases hm : 0 ≤ m
    · obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [show n = -(r:ℤ) by omega]
      exact modes_pos j r
    obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    rw [show m = -(r:ℤ) by omega, diag_swap]
    obtain ⟨hf,hq⟩ := modes_pos j r
    refine ⟨hf.neg, ?_⟩
    simp only [Pi.neg_apply, finsum_neg_distrib]
    change -quillen j (L r) (L (-↑r)) = _
    rw [hq]
    unfold cubic
    push_cast
    ring
  · have hz : diag j (L m) (L n) = 0 := funext fun k => by simp [diag_mode,h]
    simp [hz,h,Function.HasFiniteSupport]

-- This step is needed before distributing finsum over addition.
lemma finite_diag (j : ℤ) (D E : Witt) : Function.HasFiniteSupport (diag j D E) := by
  induction D using wind with
  | add A B ha hb => rw [diag_add]; exact ha.add hb
  | smul c A ha =>
    rw [diag_smul]
    exact Function.HasFiniteSupport.mul_right (fun _ => c) ha
  | l m =>
    rw [diag_swap]
    apply Function.HasFiniteSupport.neg
    induction E using wind with
    | add A B ha hb => rw [diag_add]; exact ha.add hb
    | smul c A ha =>
      rw [diag_smul]
      exact Function.HasFiniteSupport.mul_right (fun _ => c) ha
    | l n => exact (modes j n m).1

lemma qswap (j : ℤ) (D E : Witt) : quillen j D E = -quillen j E D := by
  change (∑ᶠ k, diag j D E k) = -∑ᶠ k, diag j E D k
  simp only [diag_swap j D E, Pi.neg_apply, finsum_neg_distrib]

lemma qadd (j : ℤ) (D E F : Witt) :
    quillen j (D+E) F = quillen j D F + quillen j E F := by
  change (∑ᶠ k, diag j (D+E) F k) = _
  rw [diag_add]
  exact finsum_add_distrib (finite_diag j D F) (finite_diag j E F)

lemma qsmul (j : ℤ) (c : ℂ) (D E : Witt) :
    quillen j (c • D) E = c • quillen j D E := by
  change (∑ᶠ k, diag j (c • D) E k) = _
  rw [diag_smul]
  exact (mul_finsum (diag j D E) c).symm

abbrev Form := Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ

def Q (j : ℤ) : Form := LinearMap.mk₂ ℂ (quillen j) (qadd j) (qsmul j)
  (by intro D E F; rw [qswap, qadd, qswap j E D, qswap j F D]; ring)
  (by intro c D E; rw [qswap, qsmul, qswap j E D, smul_neg, neg_neg])

lemma Qmode (j m n : ℤ) :
    Q j (L m) (L n) = if m+n = 0 then factor j * cubic m else 0 := (modes j m n).2

lemma form_ext {u v : Form} (h : ∀ m n, u (L m) (L n) = v (L m) (L n)) : u = v := by
  apply LinearMap.ext
  intro D
  induction D using wind with
  | add A B ha hb => rw [map_add, map_add, ha, hb]
  | smul c A ha => rw [map_smul, map_smul, ha]
  | l m =>
    apply LinearMap.ext
    intro E
    induction E using wind with
    | add A B ha hb => rw [map_add, map_add, ha, hb]
    | smul c A ha => rw [map_smul, map_smul, ha]
    | l n => exact h m n

lemma scale (j : ℤ) : Q j = factor j • Q 0 := by
  apply form_ext
  intro m n
  simp [Qmode, factor]

lemma wadd (D E F : Witt) : ⁅D+E,F⁆ = ⁅D,F⁆ + ⁅E,F⁆ := add_lie D E F
lemma wadd' (D E F : Witt) : ⁅D,E+F⁆ = ⁅D,E⁆ + ⁅D,F⁆ := lie_add D E F
lemma wsmul (c : ℂ) (D E : Witt) : ⁅c • D,E⁆ = c • ⁅D,E⁆ := smul_lie c D E
lemma wsmul' (c : ℂ) (D E : Witt) : ⁅D,c • E⁆ = c • ⁅D,E⁆ := lie_smul c D E

lemma qjac_modes (j m n p : ℤ) :
    Q j ⁅L m,L n⁆ (L p) + Q j ⁅L n,L p⁆ (L m) + Q j ⁅L p,L m⁆ (L n) = 0 := by
  simp only [bracket, map_smul, LinearMap.smul_apply, smul_eq_mul, Qmode]
  by_cases h : m+n+p = 0
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
    rw [show p = -(m+n) by omega]
    unfold cubic
    push_cast
    ring
  · rw [if_neg h, if_neg (by omega), if_neg (by omega)]
    ring

lemma qcycle (j : ℤ) : IsCocycle (Q j) := by
  constructor
  · intro D
    change quillen j D D = 0
    linear_combination (1/2:ℂ) * qswap j D D
  intro D E F
  induction D using wind with
  | l m =>
    induction E using wind with
    | l n =>
      induction F using wind with
      | l p => exact qjac_modes j m n p
      | add A B ha hb =>
        simp only [wadd, wadd', map_add, LinearMap.add_apply]
        linear_combination ha + hb
      | smul c A ha =>
        simp only [wsmul, wsmul', map_smul, LinearMap.smul_apply, smul_eq_mul]
        linear_combination c * ha
    | add A B ha hb =>
      simp only [wadd, wadd', map_add, LinearMap.add_apply]
      linear_combination ha + hb
    | smul c A ha =>
      simp only [wsmul, wsmul', map_smul, LinearMap.smul_apply, smul_eq_mul]
      linear_combination c * ha
  | add A B ha hb =>
    simp only [wadd, wadd', map_add, LinearMap.add_apply]
    linear_combination ha + hb
  | smul c A ha =>
    simp only [wsmul, wsmul', map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination c * ha

lemma factor_ne (j : ℤ) : factor j ≠ 0 := by
  have h : 6*j^2 - 6*j + 1 ≠ 0 := by omega
  unfold factor
  exact_mod_cast h

lemma jac_right {G : Type} [LieRing G] (D E F : G) :
    ⁅⁅D,E⁆,F⁆ + ⁅⁅E,F⁆,D⁆ + ⁅⁅F,D⁆,E⁆ = 0 := by
  rw [← lie_skew ⁅D,E⁆ F, ← lie_skew ⁅E,F⁆ D, ← lie_skew ⁅F,D⁆ E, ← neg_add, ← neg_add,
      lie_jacobi, neg_zero]

def cob (f : Witt →ₗ[ℂ] ℂ) : Form := LinearMap.mk₂ ℂ (fun D E => f ⁅D,E⁆)
  (by intros; rw [wadd, map_add]) (by intros; rw [wsmul, map_smul])
  (by intros; rw [wadd', map_add]) (by intros; rw [wsmul', map_smul])

lemma cob_apply (f : Witt →ₗ[ℂ] ℂ) (D E : Witt) : cob f D E = f ⁅D,E⁆ := rfl

lemma cob_cycle (f : Witt →ₗ[ℂ] ℂ) : IsCocycle (cob f) := by
  constructor
  · intro D
    rw [cob_apply, show ⁅D,D⁆ = 0 from lie_self D, map_zero]
  intro D E F
  simp only [cob_apply, ← map_add, jac_right, map_zero]

lemma cycle_sub {u v : Form} (hu : IsCocycle u) (hv : IsCocycle v) : IsCocycle (u-v) := by
  constructor
  · intro D
    simp [hu.1, hv.1]
  intro D E F
  simp only [LinearMap.sub_apply]
  linear_combination hu.2 D E F - hv.2 D E F

lemma cycle_smul {v : Form} (hv : IsCocycle v) (c : ℂ) : IsCocycle (c • v) := by
  constructor
  · intro D
    simp [hv.1]
  intro D E F
  simp only [LinearMap.smul_apply, smul_eq_mul]
  linear_combination c * hv.2 D E F

lemma skew {v : Form} (hv : IsCocycle v) (D E : Witt) : v D E = -v E D := by
  have h := hv.1 (D+E)
  simp only [map_add, LinearMap.add_apply, hv.1, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

def onModes (g : ℤ → ℂ) : Witt →ₗ[ℂ] ℂ :=
  (Finsupp.lsum ℂ fun n : ℤ => LinearMap.toSpanSingleton ℂ ℂ (g (n-1))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap ∘ₗ
    (⟨⟨fun D : Witt => D (T 1), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Witt →ₗ[ℂ] P)

lemma onModes_L (g : ℤ → ℂ) (n : ℤ) : onModes g (L n) = g n := by
  change Finsupp.lsum ℂ (fun i : ℤ => LinearMap.toSpanSingleton ℂ ℂ (g (i-1)))
    ((L n (T 1)).coeff) = _
  rw [Lz]
  change Finsupp.lsum ℂ _ (Finsupp.single (n+1) (1:ℂ)) = _
  simp

lemma jac_mode {v : Form} (hv : IsCocycle v) (m n p : ℤ) :
    ((n:ℂ)-m)*v (L (m+n)) (L p) + ((p:ℂ)-n)*v (L (n+p)) (L m) +
    ((m:ℂ)-p)*v (L (p+m)) (L n) = 0 := by
  simpa only [bracket, map_smul, LinearMap.smul_apply, smul_eq_mul] using hv.2 (L m) (L n) (L p)

-- Jacobi with mode 0 kills entries off m+n = 0. Mode 1 propagates the zero at (2,-2).
lemma vanishes {v : Form} (hv : IsCocycle v)
    (h0 : ∀ n, v (L 0) (L n) = 0) (h1 : v (L 1) (L (-1)) = 0)
    (h2 : v (L 2) (L (-2)) = 0) : v = 0 := by
  have off (m n : ℤ) (h : m+n ≠ 0) : v (L m) (L n) = 0 := by
    have e := jac_mode hv 0 m n
    rw [zero_add, add_zero, skew hv (L (m+n)) (L 0), h0, skew hv (L n) (L m)] at e
    have hn : (m:ℂ)+n ≠ 0 := by exact_mod_cast h
    apply (mul_eq_zero.mp (show ((m:ℂ)+n)*v (L m) (L n) = 0 from ?_)).resolve_left hn
    push_cast at e
    linear_combination e
  have pos (r : ℕ) : v (L (r+2)) (L (-(r+2))) = 0 := by
    induction r with
    | zero => simpa using h2
    | succ r ih =>
      have e := jac_mode hv 1 (r+2) (-(r+2+1))
      rw [show 1+((r:ℤ)+2) = (r:ℤ)+2+1 by omega,
          show (r:ℤ)+2 + -(r+2+1) = -1 by omega,
          show -((r:ℤ)+2+1)+1 = -(r+2) by omega,
          skew hv (L (-1)) (L 1), h1, skew hv (L (-(r+2))) (L (r+2)), ih] at e
      simp only [neg_zero, mul_zero, add_zero] at e
      rw [Nat.cast_succ, show (r:ℤ)+1+2 = r+2+1 by omega]
      apply (mul_eq_zero.mp e).resolve_left
      exact_mod_cast (show (r:ℤ)+2-1 ≠ 0 by omega)
  have nonneg (m : ℤ) (hm : 0 ≤ m) : v (L m) (L (-m)) = 0 := by
    by_cases z : m = 0
    · subst m; apply h0
    by_cases o : m = 1
    · subst m; exact h1
    obtain ⟨r,hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m-2 by omega)
    rw [show m = (r:ℤ)+2 by omega]
    exact pos r
  apply form_ext
  intro m n
  change v (L m) (L n) = 0
  by_cases h : m+n = 0
  · by_cases hm : 0 ≤ m
    · rw [show n = -m by omega]; exact nonneg m hm
    rw [skew hv, show m = -n by omega, nonneg n (by omega), neg_zero]
  exact off m n h

-- Choose the coboundary on nonzero modes using (0,n), and at zero using (1,-1).
lemma classify (j : ℤ) (u : Form) (hu : IsCocycle u) :
    ∃! c : ℂ, ∃ f : Witt →ₗ[ℂ] ℂ, ∀ D E, u D E = c * quillen j D E + f ⁅D,E⁆ := by
  let g : ℤ → ℂ := fun n => if n = 0 then -u (L 1) (L (-1))/2 else u (L 0) (L n)/n
  let f := onModes g
  let w := u - cob f
  have hw : IsCocycle w := cycle_sub hu (cob_cycle f)
  have w0 (n : ℤ) : w (L 0) (L n) = 0 := by
    by_cases hn : n = 0
    · subst n; exact hw.1 _
    have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    simp [w, cob_apply, bracket, f, onModes_L, g, hn]
    field_simp
    ring
  have w1 : w (L 1) (L (-1)) = 0 := by
    norm_num [w, cob_apply, bracket, f, onModes_L, g]
    ring
  let c := -w (L 2) (L (-2)) / factor j
  have hz : w - c • Q j = 0 := by
    apply vanishes (cycle_sub hw (cycle_smul (qcycle j) c))
    · intro n
      simp [w0, Qmode, cubic]
    · norm_num [w1, Qmode, cubic]
    · norm_num [Qmode, cubic, c]
      field_simp [factor_ne j]
      <;> ring
  have he (D E : Witt) : u D E = c * quillen j D E + f ⁅D,E⁆ := by
    have h := LinearMap.congr_fun (LinearMap.congr_fun hz D) E
    change u D E - f ⁅D,E⁆ - c * quillen j D E = 0 at h
    linear_combination h
  refine ⟨c, ⟨f,he⟩, ?_⟩
  rintro b ⟨a,ha⟩
  -- Use the pairs (1,-1) and (2,-2) to eliminate the coboundary from two presentations.
  have h (m : ℤ) :
      b * (factor j * cubic m) + (-2*(m:ℂ)) * a (L 0) =
      c * (factor j * cubic m) + (-2*(m:ℂ)) * f (L 0) := by
    have t := (ha (L m) (L (-m))).symm.trans (he (L m) (L (-m)))
    rw [(modes j m (-m)).2, if_pos (add_neg_cancel _), bracket, add_neg_cancel,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul, Int.cast_neg,
        show -(m:ℂ)-m = -2*(m:ℂ) by ring] at t
    exact t
  have h1 := h 1
  have h2 := h 2
  norm_num [cubic] at h1 h2
  apply mul_right_cancel₀ (factor_ne j)
  rw [h1] at h2
  linear_combination -h2

section Actions
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
variable (π : Witt →ₗ[ℂ] Module.End ℂ V)

lemma shift_defect (f : Witt →ₗ[ℂ] ℂ) (D E : Witt) :
    defect (shift π f) D E = defect π D E - f ⁅D,E⁆ • (1 : Module.End ℂ V) := by
  simp only [defect, shift, LinearMap.add_apply, LinearMap.smulRight_apply,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add]
  rw [smul_comm (f D) (f E)]
  abel

-- Nontriviality makes scalar multiplication of the identity injective.
lemma extract (hπ : ∀ D E, ∃ a : ℂ, defect π D E = a • (1 : Module.End ℂ V)) :
    ∃ u : Form, ∀ D E, defect π D E = u D E • (1 : Module.End ℂ V) := by
  choose a ha using hπ
  have hinj := smul_left_injective ℂ (one_ne_zero : (1 : Module.End ℂ V) ≠ 0)
  refine ⟨LinearMap.mk₂ ℂ a ?_ ?_ ?_ ?_, ha⟩
  · intro D E F
    apply hinj
    simp only [add_smul, ← ha]
    simp only [defect, map_add, wadd, add_mul, mul_add]
    abel
  · intro c D E
    apply hinj
    simp only [smul_eq_mul, mul_smul, ← ha]
    simp only [defect, map_smul, wsmul, smul_mul_assoc, mul_smul_comm, smul_sub]
  · intro D E F
    apply hinj
    simp only [add_smul, ← ha]
    simp only [defect, map_add, wadd', add_mul, mul_add]
    abel
  · intro c D E
    apply hinj
    simp only [smul_eq_mul, mul_smul, ← ha]
    simp only [defect, map_smul, wsmul', smul_mul_assoc, mul_smul_comm, smul_sub]

-- Expand the commutator Jacobi identity; scalar terms commute with every operator.
lemma defect_cycle (u : Form) (hu : ∀ D E, defect π D E = u D E • (1 : Module.End ℂ V)) :
    IsCocycle u := by
  have hinj := smul_left_injective ℂ (one_ne_zero : (1 : Module.End ℂ V) ≠ 0)
  constructor
  · intro D
    apply hinj
    simp only [← hu, defect, sub_self, show ⁅D,D⁆ = 0 from lie_self D, map_zero, zero_smul]
  intro D E F
  have eq (A B : Witt) : π ⁅A,B⁆ = (π A * π B - π B * π A) - u A B • (1 : Module.End ℂ V) := by
    rw [← hu, defect, sub_sub_cancel]
  have hj : π ⁅⁅D,E⁆,F⁆ + π ⁅⁅E,F⁆,D⁆ + π ⁅⁅F,D⁆,E⁆ = 0 := by
    rw [← map_add, ← map_add, jac_right, map_zero]
  apply hinj
  simp only [add_smul, ← hu, zero_smul, defect]
  rw [eq D E, eq E F, eq F D, ← neg_zero, ← hj]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
  abel

lemma actions (hπ : ∀ D E, ∃ a : ℂ, defect π D E = a • (1 : Module.End ℂ V)) (j : ℤ) :
    ∃! c : ℂ, ∃ f : Witt →ₗ[ℂ] ℂ, ∀ D E,
      defect (shift π f) D E = (c * quillen j D E) • (1 : Module.End ℂ V) := by
  obtain ⟨u,hu⟩ := extract π hπ
  obtain ⟨c,⟨f,hf⟩,uniq⟩ := classify j u (defect_cycle π u hu)
  refine ⟨c, ⟨f,?_⟩, ?_⟩
  · intro D E
    rw [shift_defect, hu, hf, add_smul, add_sub_cancel_right]
  rintro b ⟨g,hg⟩
  apply uniq b
  refine ⟨g, ?_⟩
  intro D E
  have h := hg D E
  rw [shift_defect, hu, ← sub_smul] at h
  exact sub_eq_iff_eq_add.mp ((smul_left_inj (one_ne_zero : (1 : Module.End ℂ V) ≠ 0)).mp h)

end Actions

end CircleModes

open CircleModes

theorem OMA.solution : type_of% @OMA.S_mo_480131.main := by
  refine ⟨fun j => ⟨Q j, qcycle j, fun _ _ => rfl⟩, ?_, classify, ?_⟩
  · intro j D E
    exact LinearMap.congr_fun (LinearMap.congr_fun (scale j) D) E
  · intro V _ _ _ π
    exact actions π

