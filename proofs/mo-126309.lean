import OMAStatements.S_mo_126309

-- Problem: mo-126309
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_126309
open PadicInt Polynomial

namespace Conic126309

variable {p : ℕ} [hp : Fact p.Prime]

lemma residue_zero (x : ℤ_[p]) : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

lemma norm_one {x : ℤ_[p]} (h : toZMod x ≠ 0) : ‖x‖ = 1 := by
  exact le_antisymm x.norm_le_one (not_lt.mp fun hl =>
    h ((residue_zero x).mpr ((norm_lt_one_iff_dvd x).mp hl)))

lemma lift_sq (h2 : p ≠ 2) (a : ℤ_[p]) (ha : toZMod a ≠ 0)
    (hs : IsSquare (toZMod a)) : ∃ z : ℤ_[p], z ^ 2 = a := by
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp hs
  let b : ℤ_[p] := r.val
  have hb : toZMod b = r := by simp [b]
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp [hr] at ha
  have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by
    rwa [ZMod.ringChar_zmod_n])
  have hd : ‖(2 : ℤ_[p]) * b‖ = 1 := norm_one (by
    simp only [map_mul, map_ofNat, hb]
    exact mul_ne_zero htwo hr0)
  have he : ‖b ^ 2 - a‖ < 1 := by
    rw [norm_lt_one_iff_dvd, ← residue_zero]
    simp [hb, hr]
  let F : ℤ_[p][X] := X ^ 2 - C a
  have hF : ‖F.aeval b‖ < ‖F.derivative.aeval b‖ ^ 2 := by
    norm_num [F, derivative_X_pow, -norm_mul, hd]
    exact he
  obtain ⟨z, hz, _⟩ := hensels_lemma hF
  exact ⟨z, sub_eq_zero.mp (by simpa [F] using hz)⟩

lemma represent_one (h2 : p ≠ 2) {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ x y : ZMod p, u * x ^ 2 + v * y ^ 2 = 1 := by
  have hf : (C u * X ^ 2).degree = 2 := by rw [degree_C_mul_X_pow 2 hu]; norm_num
  have hg : (C v * X ^ 2 - 1).degree = 2 := by
    rw [degree_sub_eq_left_of_degree_lt, degree_C_mul_X_pow 2 hv]
    · norm_num
    · rw [degree_one, degree_C_mul_X_pow 2 hv]
      norm_num
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic hf hg
    (by rw [ZMod.card]; exact Nat.odd_iff.mp (hp.out.odd_of_ne_two h2))
  refine ⟨x, y, sub_eq_zero.mp ?_⟩
  simpa [← add_sub_assoc] using h

lemma units (h2 : p ≠ 2) (u v : ℤ) (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v) :
    H p u v := by
  obtain ⟨x, y, h⟩ := represent_one h2
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv)
  let a : ℤ_[p] := u * (x.val : ℤ_[p]) ^ 2 + v * (y.val : ℤ_[p]) ^ 2
  have ha : toZMod a = 1 := by simpa [a] using h
  obtain ⟨z, hz⟩ := lift_sq h2 a (by simp [ha]) (by rw [ha]; exact ⟨1, by simp⟩)
  have hne : z ≠ 0 := by
    rintro rfl
    rw [← hz] at ha
    simp at ha
  refine ⟨x.val, y.val, z, fun e => hne (coe_eq_zero.mp e.2.2), ?_⟩
  simpa [a, -ZMod.natCast_val] using congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) hz

lemma all_zero {u x y z : ℤ_[p]} (hu : ¬ IsSquare (toZMod u))
    (h : z ^ 2 = u * x ^ 2 + p * y ^ 2) :
    toZMod x = 0 ∧ toZMod y = 0 ∧ toZMod z = 0 := by
  have h₀ : toZMod z ^ 2 = toZMod u * toZMod x ^ 2 := by
    simpa using congrArg toZMod h
  have hx : toZMod x = 0 := by
    by_contra hn
    apply hu
    rw [isSquare_iff_exists_sq]
    exact ⟨toZMod z / toZMod x, by rw [div_pow, eq_div_iff (pow_ne_zero 2 hn), h₀]⟩
  have hz : toZMod z = 0 := by simpa [hx] using h₀
  refine ⟨hx, ?_, hz⟩
  obtain ⟨s, hs⟩ := (residue_zero x).mp hx
  obtain ⟨t, ht⟩ := (residue_zero z).mp hz
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hy : y ^ 2 = p * (t ^ 2 - u * s ^ 2) := by
    apply mul_left_cancel₀ hp0
    rw [hs, ht] at h
    linear_combination -h
  have : toZMod y ^ 2 = 0 := by rw [← map_pow, hy]; simp
  simpa using this

lemma largest {K : Type*} [NormedField K] (x y z : K)
    (hn : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    ∃ t : K, t ≠ 0 ∧ ‖x‖ ≤ ‖t‖ ∧ ‖y‖ ≤ ‖t‖ ∧ ‖z‖ ≤ ‖t‖ ∧
      (x = t ∨ y = t ∨ z = t) := by
  have ex : ∃ t : K, ‖x‖ ≤ ‖t‖ ∧ ‖y‖ ≤ ‖t‖ ∧ ‖z‖ ≤ ‖t‖ ∧
      (x = t ∨ y = t ∨ z = t) := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · rcases le_total ‖y‖ ‖z‖ with g | g
      · exact ⟨z, h.trans g, g, le_rfl, .inr (.inr rfl)⟩
      · exact ⟨y, h, le_rfl, g, .inr (.inl rfl)⟩
    · rcases le_total ‖x‖ ‖z‖ with g | g
      · exact ⟨z, g, h.trans g, le_rfl, .inr (.inr rfl)⟩
      · exact ⟨x, le_rfl, h, g, .inl rfl⟩
  obtain ⟨t, hx, hy, hz, he⟩ := ex
  refine ⟨t, ?_, hx, hy, hz, he⟩
  rintro rfl
  simp at hx hy hz
  exact hn ⟨hx, hy, hz⟩

lemma nonsquare (u : ℤ) (hu : ¬ IsSquare (u : ZMod p)) : ¬ H p u p := by
  rintro ⟨x, y, z, hn, he⟩
  obtain ⟨t, ht, hx, hy, hz, heq⟩ := largest x y z hn
  have small (w : ℚ_[p]) (hw : ‖w‖ ≤ ‖t‖) : ‖w / t‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr ht)]
    exact hw
  let a : ℤ_[p] := ⟨x / t, small x hx⟩
  let b : ℤ_[p] := ⟨y / t, small y hy⟩
  let c : ℤ_[p] := ⟨z / t, small z hz⟩
  have eqn : c ^ 2 = u * a ^ 2 + p * b ^ 2 := by
    apply PadicInt.ext
    change (z / t) ^ 2 = (u : ℚ_[p]) * (x / t) ^ 2 + p * (y / t) ^ 2
    rw [div_pow, div_pow, div_pow, he, add_div, mul_div_assoc, mul_div_assoc]
  obtain ⟨ha, hb, hc⟩ := all_zero (u := (u : ℤ_[p])) (by simpa using hu) eqn
  have not_one (w : ℤ_[p]) (hw : toZMod w = 0) (hw' : (w : ℚ_[p]) = 1) : False := by
    have hw1 : w = 1 := PadicInt.ext hw'
    simp [hw1] at hw
  rcases heq with rfl | rfl | rfl
  · exact not_one a ha (div_self ht)
  · exact not_one b hb (div_self ht)
  · exact not_one c hc (div_self ht)

lemma diagonal_to_neg_one (h : H p p p) : H p (-1) p := by
  obtain ⟨x, y, z, hn, he⟩ := h
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨y, z / p, x, ?_, ?_⟩
  · rintro ⟨hy, hz, hx⟩
    exact hn ⟨hx, hy, (div_eq_zero_iff.mp hz).resolve_right hp0⟩
  · field_simp
    linear_combination -he

lemma diagonal_of_one (h2 : p ≠ 2) (h : p % 4 = 1) (a : ℚ_[p]) : H p a a := by
  have hs : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨z, hz⟩ := lift_sq h2 (-1) (by simp) (by simpa using hs)
  have hz' : (z : ℚ_[p]) ^ 2 = -1 := by
    simpa using congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) hz
  exact ⟨z, 1, 0, by simp, by simp [hz']⟩

end Conic126309

open Conic126309

theorem OMA.solution : type_of% @OMA.S_mo_126309.main := by
  intro p hp h2
  have forward : H p p p → p % 4 = 1 := by
    intro h
    have hn : p % 4 ≠ 3 := by
      intro h3
      have hu : ¬ IsSquare ((-1 : ℤ) : ZMod p) := by
        simpa using (mt ZMod.exists_sq_eq_neg_one_iff.mp (not_not.mpr h3))
      exact nonsquare (-1) hu (by simpa using diagonal_to_neg_one h)
    have := Nat.odd_iff.mp (hp.out.odd_of_ne_two h2)
    omega
  exact ⟨units h2, nonsquare, ⟨forward, fun h => diagonal_of_one h2 h p⟩,
    ⟨fun h => forward (h p (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
     fun h a _ => diagonal_of_one h2 h a⟩⟩
