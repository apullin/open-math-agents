import OMAStatements.S_mo_507391

-- Problem: mo-507391
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_507391

namespace Lefschetz

variable {R : Type*} [CommRing R]

lemma cancellation (L : R) :
    (∃ X Y : R, X ≠ Y ∧ X * L = Y * L) ↔ annIdeal L ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, y, hne, he⟩
    refine ⟨x - y, ?_, sub_ne_zero.mpr hne⟩
    change L * (x - y) = 0
    rw [mul_comm, sub_mul, he, sub_self]
  · rintro ⟨x, hx, hne⟩
    refine ⟨x, 0, hne, ?_⟩
    rw [zero_mul, mul_comm]
    exact hx

lemma realization (L : R) {S : Type*} [CommRing S] (φ : R →+* S)
    (h : ∀ y : S, φ L * y = 0 → y = 0) : annIdeal L ≤ RingHom.ker φ := by
  intro x hx
  change L * x = 0 at hx
  apply RingHom.mem_ker.mpr
  apply h
  rw [← map_mul, hx, map_zero]

lemma away_zero (L x : R) :
    algebraMap R (Localization.Away L) x = 0 ↔ ∃ n : ℕ, L ^ n * x = 0 := by
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers L)]
  constructor
  · rintro ⟨⟨m, hm⟩, hx⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff m L).mp hm
    exact ⟨n, hx⟩
  · rintro ⟨n, hx⟩
    exact ⟨⟨L ^ n, ⟨n, rfl⟩⟩, hx⟩

lemma ann_le_kernel (L : R) :
    annIdeal L ≤ RingHom.ker (algebraMap R (Localization.Away L)) := by
  intro x hx
  exact RingHom.mem_ker.mpr ((away_zero L x).mpr ⟨1, by rw [pow_one]; exact hx⟩)

lemma stable (L : R) :
    annIdeal L = RingHom.ker (algebraMap R (Localization.Away L)) ↔
      annIdeal (L ^ 2) = annIdeal L := by
  constructor
  · intro h
    apply le_antisymm
    · intro x hx
      rw [h, RingHom.mem_ker, away_zero]
      exact ⟨2, hx⟩
    · intro x hx
      change L * x = 0 at hx
      change L ^ 2 * x = 0
      rw [sq, mul_assoc, hx, mul_zero]
  · intro h
    refine le_antisymm (ann_le_kernel L) ?_
    intro x hx
    obtain ⟨n, hn⟩ := (away_zero L x).mp (RingHom.mem_ker.mp hx)
    clear hx
    induction n generalizing x with
    | zero =>
      simp only [pow_zero, one_mul] at hn
      exact hn ▸ (annIdeal L).zero_mem
    | succ n ih =>
      rw [pow_succ, mul_assoc] at hn
      rw [← h]
      change L ^ 2 * x = 0
      rw [sq, mul_assoc]
      exact ih hn

open MvPolynomial

lemma relation : zdL * zdE = 0 := by
  unfold zdL zdE
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma model_ann : annIdeal zdL = Ideal.span {zdE} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change zdL * Ideal.Quotient.mk _ p = 0 at hx
    unfold zdL at hx
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    obtain ⟨q, hq⟩ := hx
    rw [mul_assoc] at hq
    have hp := mul_left_cancel₀ (X_ne_zero _) hq
    rw [Ideal.mem_span_singleton, hp, map_mul]
    exact dvd_mul_right _ _
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr relation)

lemma evaluate (a b : ℤ) (h : a * b = 0) :
    ∃ φ : ZDMot →+* ℤ, φ zdL = a ∧ φ zdE = b := by
  let f := MvPolynomial.eval ![a, b]
  refine ⟨Ideal.Quotient.lift _ f ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [f, h]
  · simp [zdL, f]
  · simp [zdE, f]

end Lefschetz

open Lefschetz

theorem OMA.solution : type_of% @OMA.S_mo_507391.main := by
  constructor
  · intro R _ L
    exact ⟨cancellation L, fun _ _ φ h => realization L φ h, away_zero L,
      ann_le_kernel L, stable L⟩
  · obtain ⟨f, hf, _⟩ := evaluate 1 0 (mul_zero _)
    obtain ⟨g, hg, he⟩ := evaluate 0 1 (zero_mul _)
    refine ⟨?_, ?_, relation, model_ann, (away_zero zdL zdE).mpr
      ⟨1, by rw [pow_one]; exact relation⟩, ?_, fun q => evaluate q 0 (mul_zero q)⟩
    · intro h
      rw [h, map_zero] at hf
      exact zero_ne_one hf
    · intro h
      rw [h, map_zero] at he
      exact zero_ne_one he
    · rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      rintro ⟨x, hx⟩
      rw [hx, map_mul, hg, zero_mul] at he
      exact zero_ne_one he
