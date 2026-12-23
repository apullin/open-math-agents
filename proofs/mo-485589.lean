import OMAStatements.S_mo_485589

-- Problem: mo-485589
-- Credit: @apullin
-- Counterexample from the comment on https://mathoverflow.net/q/485589
open OMA.S_mo_485589 MvPolynomial

namespace Quadric

variable {k : Type*} [Field k]

abbrev Exp4 := Fin 4 →₀ ℕ
abbrev Poly4 (K : Type*) [Field K] := MvPolynomial (Fin 4) K

noncomputable def vec (a b c d : ℕ) : Exp4 :=
  Finsupp.equivFunOnFinite.symm ![a,b,c,d]

lemma vec_apply (a b c d : ℕ) (i : Fin 4) : vec a b c d i = ![a,b,c,d] i := rfl

noncomputable def expMap (m : Exp4) : Exp4 :=
  vec (m 0 + m 1) (m 2 + m 3) (m 0 + m 2) (m 1 + m 3)

noncomputable def rep (m : Exp4) : Exp4 :=
  vec (m 0 - m 3) (min (m 0) (m 3)) (min (m 1) (m 2)) (m 3 - m 0)

lemma exp_rep (m : Exp4) (h : m 0 + m 1 = m 2 + m 3) : expMap (rep m) = m := by
  ext i
  fin_cases i <;> simp [expMap, rep, vec_apply] <;> omega

noncomputable def gens (K : Type*) [Field K] : Fin 4 → Poly4 K :=
  ![X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3]

lemma range_gens : (aeval (R := k) (gens k)).range = invariantSubring k := by
  rw [aeval_range, invariantSubring]
  congr 1
  ext y
  simp [Set.mem_range, Fin.exists_fin_succ, gens, eq_comm]
  tauto

lemma eval_exp (m : Exp4) (c : k) :
    aeval (gens k) (monomial m c) = monomial (expMap m) c := by
  rw [aeval_monomial, Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (by simp)]
  rw [Fin.prod_univ_four]
  change C c * ((X 0 * X 2) ^ m 0 * (X 0 * X 3) ^ m 1 * (X 1 * X 2) ^ m 2 *
    (X 1 * X 3) ^ m 3) = _
  simp only [ mul_pow, X_pow_eq_monomial, monomial_mul,
    C_mul_monomial, one_mul, mul_one]
  apply congrArg (fun s => monomial s c)
  ext i
  fin_cases i <;> simp [expMap, vec_apply, Finsupp.single_apply]

lemma balanced (f : Poly4 k) :
    f ∈ invariantSubring k ↔ ∀ m ∈ f.support, m 0 + m 1 = m 2 + m 3 := by
  rw [← range_gens, AlgHom.mem_range]
  constructor
  · rintro ⟨p, rfl⟩ m
    contrapose!
    intro h
    rw [mem_support_iff, not_not, p.as_sum, map_sum, coeff_sum]
    apply Finset.sum_eq_zero
    intro v _
    rw [eval_exp, coeff_monomial, if_neg]
    rintro rfl
    simp [expMap, vec_apply] at h
    omega
  · intro h
    refine ⟨∑ m ∈ f.support, monomial (rep m) (f.coeff m), ?_⟩
    rw [map_sum]
    conv_rhs => rw [f.as_sum]
    exact Finset.sum_congr rfl fun m hm => by rw [eval_exp, exp_rep m (h m hm)]

noncomputable def rel (K : Type*) [Field K] : Ideal (Poly4 K) :=
  Ideal.span {X 0 * X 3 - X 1 * X 2}

lemma normal (m : Exp4) :
    Ideal.Quotient.mk (rel k) (monomial (rep (expMap m)) 1) =
      Ideal.Quotient.mk (rel k) (monomial m 1) := by
  let t := min (m 0) (m 3)
  let u := vec (m 0 - t) (m 1) (m 2) (m 3 - t)
  have h (i j : Fin 4) :
      monomial (u + (Finsupp.single i t + Finsupp.single j t)) (1 : k) =
        monomial u 1 * (X i * X j) ^ t := by
    rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul, one_mul, one_mul]
  have hl : rep (expMap m) = u + (Finsupp.single 1 t + Finsupp.single 2 t) := by
    ext i
    fin_cases i <;> simp [rep, expMap, vec_apply, u, t, Finsupp.single_apply] <;> omega
  have hr : m = u + (Finsupp.single 0 t + Finsupp.single 3 t) := by
    ext i
    fin_cases i <;> simp [vec_apply, u, t, Finsupp.single_apply] <;> omega
  have he : Ideal.Quotient.mk (rel k) (X 0 * X 3) = Ideal.Quotient.mk (rel k) (X 1 * X 2) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [hl, hr, h, h, map_mul, map_mul, map_pow, map_pow, he]

lemma ker_gens : RingHom.ker (aeval (R := k) (gens k)) = rel k := by
  let q := Ideal.Quotient.mkₐ k (rel k)
  let l := (basisMonomials (Fin 4) k).constr k (fun m => q (monomial (rep m) 1))
  have hl : l.comp (aeval (R := k) (gens k)).toLinearMap = q.toLinearMap := by
    apply (basisMonomials (Fin 4) k).ext
    intro m
    change l (aeval (gens k) (monomial m (1 : k))) = q (monomial m 1)
    rw [eval_exp]
    change l (basisMonomials (Fin 4) k (expMap m)) = _
    unfold l
    rw [Module.Basis.constr_basis]
    exact normal m
  apply le_antisymm
  · intro f hf
    change aeval (gens k) f = 0 at hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q.toLinearMap f = 0
    rw [← hl, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hf, map_zero]
  · rw [rel, Ideal.span_singleton_le_iff_mem]
    change aeval (gens k) (X 0 * X 3 - X 1 * X 2) = 0
    simp [gens]
    ring

noncomputable def g (K : Type*) [Field K] (i : Fin 4) : invariantSubring K :=
  ⟨gens K i, by rw [← range_gens, AlgHom.mem_range]; exact ⟨X i, aeval_X _ _⟩⟩

lemma term_val (m : Exp4) (c : k) :
    (aeval (g k) (monomial m c) : invariantSubring k).val = monomial (expMap m) c := by
  have h : (invariantSubring k).val.comp (aeval (g k)) = aeval (R := k) (gens k) := by
    ext i
    simp [g]
  exact (DFunLike.congr_fun h (monomial m c)).trans (eval_exp m c)

lemma by_terms (I : Ideal (invariantSubring k)) (f : invariantSubring k)
    (h : ∀ m ∈ f.val.support, ∃ i, (rep m) i ≠ 0 ∧ g k i ∈ I) : f ∈ I := by
  have he : f = ∑ m ∈ f.val.support, aeval (g k) (monomial (rep m) (f.val.coeff m)) := by
    apply Subtype.ext
    change f.val = (invariantSubring k).val (∑ m ∈ f.val.support, aeval (g k) (monomial (rep m) (f.val.coeff m)))
    rw [map_sum]
    conv_lhs => rw [f.val.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact (term_val (rep m) (f.val.coeff m) |>.trans (by rw [exp_rep m ((balanced f.val).mp f.property m hm)])).symm
  rw [he]
  refine I.sum_mem fun m hm => ?_
  obtain ⟨i, hi, hiI⟩ := h m hm
  obtain ⟨p, hp⟩ := (X_dvd_monomial (r := f.val.coeff m)).mpr (Or.inr hi)
  rw [hp, map_mul, aeval_X]
  exact I.mul_mem_right _ hiI

lemma mem_image (f : invariantSubring k) : f ∈ imagePrime k ↔ X 3 ∣ f.val :=
  Ideal.mem_span_singleton

lemma mem_origin (f : invariantSubring k) : f ∈ originMaximal k ↔ constantCoeff f.val = 0 :=
  Iff.rfl

lemma image_eq : imagePrime k = Ideal.span {g k 1, g k 3} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨p, hp⟩ := (mem_image f).mp hf
    apply by_terms
    intro m hm
    have hm3 : m 3 ≠ 0 := by
      intro hz
      apply mem_support_iff.mp hm
      rw [hp, mul_comm, coeff_mul_X', if_neg (by simp [hz])]
    by_cases h : rep m 1 = 0
    · refine ⟨3, ?_, Ideal.subset_span (by simp)⟩
      simp [rep, vec_apply] at h ⊢
      omega
    · exact ⟨1, h, Ideal.subset_span (by simp)⟩
  · rw [Ideal.span_le]
    rintro x (rfl | hx)
    · apply (mem_image _).mpr
      exact dvd_mul_left _ _
    · rw [Set.mem_singleton_iff] at hx
      subst x
      apply (mem_image _).mpr
      exact dvd_mul_left _ _

lemma origin_eq : originMaximal k = Ideal.span {g k 0, g k 1, g k 2, g k 3} := by
  apply le_antisymm
  · intro f hf
    apply by_terms
    intro m hm
    have hn : rep m ≠ 0 := by
      intro he
      have hz := exp_rep m ((balanced f.val).mp f.property m hm)
      rw [he] at hz
      have h0 : m = 0 := hz.symm.trans (by ext i; fin_cases i <;> simp [expMap, vec_apply])
      rw [h0] at hm
      exact mem_support_iff.mp hm ((mem_origin f).mp hf)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show ⇑(rep m) ≠ ⇑(0 : Exp4) from fun h => hn (DFunLike.coe_injective h))
    refine ⟨i, hi, Ideal.subset_span ?_⟩
    fin_cases i <;> simp
  · rw [Ideal.span_le]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_origin]
    simp [g, gens]

lemma clear_principal {R : Type*} [CommRing R] (M : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization M S] (I : Ideal R)
    (hp : (I.map (algebraMap R S)).IsPrincipal) :
    ∃ g ∈ I, ∀ x ∈ I, ∃ s ∈ M, g ∣ s * x := by
  let φ := algebraMap R S
  obtain ⟨z, hz⟩ := hp.principal
  change I.map φ = Ideal.span {z} at hz
  have hzI : z ∈ I.map φ := hz.symm ▸ (Ideal.subset_span (Set.mem_singleton z) :
      z ∈ Ideal.span ({z} : Set S))
  obtain ⟨⟨g,u⟩, hgu⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hzI
  change z * φ u.val = φ g.val at hgu
  refine ⟨g.val, g.property, fun x hx => ?_⟩
  have h : φ x ∈ Ideal.map φ (Ideal.span {g.val}) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, ← hgu]
    have hd : z ∣ φ x := by
      apply Ideal.mem_span_singleton.mp
      rw [← hz]
      exact Ideal.mem_map_of_mem φ hx
    apply dvd_trans _ hd
    simpa using mul_dvd_mul_left z ((IsLocalization.map_units S u).dvd : φ u.val ∣ (1 : S))
  simpa only [Ideal.mem_span_singleton] using
    (IsLocalization.algebraMap_mem_map_algebraMap_iff M S _ x).mp h

lemma cancel_power {R : Type*} [CommRing R] [IsDomain R] {p g s : R}
    (hp : Prime p) (h : ¬p ∣ g) (n : ℕ) (hd : g ∣ s * p ^ n) : g ∣ s := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ p] at hd
    exact ih ((hp.left_dvd_or_dvd_right_of_dvd_mul hd).resolve_left h)

lemma d_power {n : ℕ} (f : invariantSubring k) (hf : f ∈ symbolicPower k n) :
    X 3 ^ n ∣ f.val := by
  obtain ⟨s, hs, hsf⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (imagePrime k).primeCompl (Localization.AtPrime (imagePrime k)) (imagePrime k ^ n) f).mp hf
  have hnd : ¬ X 3 ∣ s.val := fun hd => hs ((mem_image s).mpr hd)
  apply X_prime.pow_dvd_of_dvd_mul_left n hnd
  have hle : (imagePrime k).map (invariantSubring k).val ≤ Ideal.span {X 3} :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have h := Ideal.mem_map_of_mem (invariantSubring k).val hsf
  rw [Ideal.map_pow] at h
  have h' := (pow_le_pow_left' hle n) h
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h'
  exact h'

lemma denominator {s : invariantSubring k} (hs : s ∈ (originMaximal k).primeCompl)
    {q : Poly4 k} (h : q ∣ s.val) : constantCoeff q ≠ 0 := by
  intro he
  apply hs
  apply (mem_origin s).mpr
  obtain ⟨r, hr⟩ := h
  rw [hr, map_mul, he, zero_mul]

lemma nonprincipal {n : ℕ} (hn : 1 ≤ n) :
    ¬ (Ideal.map (algebraMap (invariantSubring k) (Localization.AtPrime (originMaximal k)))
        (symbolicPower k n)).IsPrincipal := by
  intro hp
  obtain ⟨f, hf, hd⟩ := clear_principal (originMaximal k).primeCompl
    (Localization.AtPrime (originMaximal k)) (symbolicPower k n) hp
  obtain ⟨q, hq⟩ := d_power f hf
  have splitD (x : invariantSubring k) (a : Poly4 k) (hx : x.val = a * X 3) :
      ∃ s ∈ (originMaximal k).primeCompl, q ∣ s.val * a ^ n := by
    have hxI : x ∈ imagePrime k := (mem_image x).mpr ⟨a, hx.trans (mul_comm _ _)⟩
    obtain ⟨s, hs, h⟩ := hd (x ^ n) (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hxI n))
    refine ⟨s, hs, ?_⟩
    have hh := map_dvd (invariantSubring k).val h
    change f.val ∣ (s * x ^ n).val at hh
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hx, mul_pow, ← mul_assoc, hq, mul_comm _ q] at hh
    exact (mul_dvd_mul_iff_right (pow_ne_zero n (X_ne_zero _))).mp hh
  obtain ⟨s, hs, ha⟩ := splitD (g k 1) (X 0) rfl
  obtain ⟨t, ht, hb⟩ := splitD (g k 3) (X 1) rfl
  have hnq : ¬ X 0 ∣ q := by
    intro h
    rcases X_prime.dvd_or_dvd (h.trans hb) with h' | h'
    · exact denominator ht h' (constantCoeff_X _ _)
    · have h01 := X_dvd_X.mp (X_prime.dvd_of_dvd_pow h')
      exact (by decide : (0 : Fin 4) ≠ 1) h01
  have hne := denominator hs (cancel_power X_prime hnq n ha)
  have hm : Finsupp.single 3 n + 0 ∈ f.val.support := by
    rw [mem_support_iff, hq, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact hne
  have hh := (balanced f.val).mp f.property _ hm
  simp [Finsupp.single_apply] at hh
  omega

end Quadric

open Quadric

theorem OMA.solution : type_of% @OMA.S_mo_485589.main := by
  intro k _
  refine ⟨balanced, ?_, inferInstance, ?_, image_eq, origin_eq, ?_, fun n hn => nonprincipal hn⟩
  · have e := Ideal.quotientKerEquivRange (aeval (R := k) (gens k))
    exact ⟨(Ideal.quotientEquivAlgOfEq k (ker_gens (k := k)).symm).trans
      (e.trans (Subalgebra.equivOfEq _ _ range_gens))⟩
  · intro h
    have ha : g k 1 ∈ imagePrime k := (mem_image _).mpr (dvd_mul_left _ _)
    rw [h, Ideal.mem_bot] at ha
    have hz : (X 0 * X 3 : Poly4 k) = 0 := congrArg Subtype.val ha
    exact mul_ne_zero (X_ne_zero _) (X_ne_zero _) hz
  · intro x hx
    obtain ⟨p, h⟩ := (mem_image x).mp hx
    rw [mem_origin, h, map_mul, constantCoeff_X, zero_mul]

