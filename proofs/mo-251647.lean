import OMAStatements.S_mo_251647

-- Problem: mo-251647
-- Credit: @apullin
-- Source: https://mathoverflow.net/questions/251647/metric-extensions-of-littlewoods-conjecture

namespace Mo251647

private def quad (u v w t : ℝ) : ℝ := u + v * t + w * t ^ 2

private def cubicNorm {R : Type*} [CommRing R] (u v w : R) : R :=
  u ^ 3 + 6 * u ^ 2 * w - 3 * u * v ^ 2 + 3 * u * v * w +
    9 * u * w ^ 2 - v ^ 3 + 3 * v * w ^ 2 + w ^ 3

private theorem map_cubicNorm {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u v w : R) :
    f (cubicNorm u v w) = cubicNorm (f u) (f v) (f w) := by
  simp only [cubicNorm, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- The product of the quadratic evaluations is its norm in the cubic algebra. -/
private theorem cubic_product (a b c u v w : ℝ)
    (ha : a ^ 3 - 3 * a + 1 = 0) (hs : b + c = -a) (hp : b * c = a ^ 2 - 3) :
    quad u v w a * (quad u v w b * quad u v w c) = cubicNorm u v w := by
  have hbc : quad u v w b * quad u v w c =
      u ^ 2 + u * v * (b + c) + u * w * ((b + c) ^ 2 - 2 * (b * c)) +
        v ^ 2 * (b * c) + v * w * (b * c) * (b + c) + w ^ 2 * (b * c) ^ 2 := by
    unfold quad
    ring
  rw [hbc, hs, hp]
  unfold quad cubicNorm
  linear_combination (-3 * u * v * w + v ^ 3 - 3 * v * w ^ 2 +
    w ^ 3 * (a ^ 3 - 3 * a - 1)) * ha

/-- Over the field of two elements the norm is one on every nonzero triple. -/
private theorem cubicNorm_mod_two (u v w : ZMod 2) :
    cubicNorm u v w = 0 → u = 0 ∧ v = 0 ∧ w = 0 := by
  revert u v w
  decide

private theorem cubicNorm_ne_zero (u v w : ℤ) (hw : w ≠ 0) : cubicNorm u v w ≠ 0 := by
  suffices ∀ k : ℕ, ∀ x y z : ℤ, z.natAbs = k → z ≠ 0 → cubicNorm x y z ≠ 0 from
    this w.natAbs u v w rfl hw
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y z hk hz hn
    have hcast : cubicNorm (x : ZMod 2) (y : ZMod 2) (z : ZMod 2) = 0 := by
      calc
        cubicNorm (x : ZMod 2) (y : ZMod 2) (z : ZMod 2) =
            ((cubicNorm x y z : ℤ) : ZMod 2) :=
          (map_cubicNorm (Int.castRingHom (ZMod 2)) x y z).symm
        _ = 0 := by rw [hn, Int.cast_zero]
    obtain ⟨hx, hy, hz'⟩ := cubicNorm_mod_two _ _ _ hcast
    obtain ⟨x', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx
    obtain ⟨y', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mp hy
    obtain ⟨z', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hz'
    have hz'0 : z' ≠ 0 := by
      intro he
      simp [he] at hz
    have hlt : z'.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      change z'.natAbs < 2 * z'.natAbs
      have := Int.natAbs_pos.mpr hz'0
      omega
    have hscale : cubicNorm (2 * x') (2 * y') (2 * z') = 8 * cubicNorm x' y' z' := by
      unfold cubicNorm
      ring
    change cubicNorm (2 * x') (2 * y') (2 * z') = 0 at hn
    rw [hscale] at hn
    exact ih _ hlt _ _ _ rfl hz'0 ((mul_eq_zero.mp hn).resolve_left (by norm_num))

/-- A nonzero integer has absolute value at least one, even after casting. -/
private theorem one_le_abs_intCast (z : ℤ) (hz : z ≠ 0) : 1 ≤ |(z : ℝ)| := by
  have hi : 1 ≤ |z| := by
    have : 0 < |z| := abs_pos.mpr hz
    omega
  exact_mod_cast hi

private theorem cubic_product_bound (a b c : ℝ) (u v w : ℤ) (hw : w ≠ 0)
    (ha : a ^ 3 - 3 * a + 1 = 0) (hs : b + c = -a) (hp : b * c = a ^ 2 - 3) :
    1 ≤ |quad u v w a| * (|quad u v w b| * |quad u v w c|) := by
  have hcast : ((cubicNorm u v w : ℤ) : ℝ) = cubicNorm (u : ℝ) (v : ℝ) (w : ℝ) :=
    map_cubicNorm (Int.castRingHom ℝ) u v w
  rw [← abs_mul, ← abs_mul, cubic_product _ _ _ _ _ _ ha hs hp, ← hcast]
  exact one_le_abs_intCast _ (cubicNorm_ne_zero _ _ _ hw)

/-- The real roots are described by the first root and the sum and product of the other two. -/
private theorem cubic_roots : ∃ a b c : ℝ,
    a ^ 3 - 3 * a + 1 = 0 ∧ b + c = -a ∧ b * c = a ^ 2 - 3 ∧
      |a| ≤ 2 ∧ |b| ≤ 2 ∧ |c| ≤ 2 := by
  let f (t : ℝ) := t ^ 3 - 3 * t + 1
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (f (1 / 2)) (f 0) := by
    constructor <;> norm_num [f]
  obtain ⟨a, ha, hroot⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1 / 2)
    (by norm_num) hf.continuousOn hz
  change a ^ 3 - 3 * a + 1 = 0 at hroot
  have ha0 : 0 ≤ a := ha.1
  have ha1 : a ≤ 1 / 2 := ha.2
  have ha2 : a ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
  refine ⟨a, a ^ 2 - 2, 2 - a - a ^ 2, hroot, by ring, ?_, ?_, ?_, ?_⟩
  · linear_combination (-a - 1) * hroot
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg a], by nlinarith⟩
  · exact abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg a]⟩

private noncomputable def constCoeff (b c : ℝ) (n : ℕ) : ℤ := ⌊(n : ℝ) * (b * c)⌋

private noncomputable def linearCoeff (b c : ℝ) (n : ℕ) : ℤ := ⌊(n : ℝ) * (-(b + c))⌋

private noncomputable def approxQuad (b c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  quad (constCoeff b c n) (linearCoeff b c n) n t

private noncomputable def floorError (s : ℝ) : ℝ := (⌊s⌋ : ℝ) - s

private theorem floorError_abs (s : ℝ) : |floorError s| ≤ 1 := by
  unfold floorError
  have hlo := Int.floor_le s
  have hhi := Int.lt_floor_add_one s
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def residual (b c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  floorError ((n : ℝ) * (b * c)) + floorError ((n : ℝ) * (-(b + c))) * t

private theorem approxQuad_eq (b c : ℝ) (n : ℕ) (t : ℝ) :
    approxQuad b c n t = (n : ℝ) * (t - b) * (t - c) + residual b c n t := by
  unfold approxQuad quad residual floorError constCoeff linearCoeff
  ring

private theorem residual_bound (b c : ℝ) (n : ℕ) (t : ℝ) (ht : |t| ≤ 2) :
    |residual b c n t| ≤ 3 := by
  let s := (n : ℝ) * (b * c)
  let r := (n : ℝ) * (-(b + c))
  change |floorError s + floorError r * t| ≤ 3
  calc
    _ ≤ |floorError s| + |floorError r * t| := abs_add_le _ _
    _ ≤ 1 + 1 * 2 := by
      rw [abs_mul]
      exact add_le_add (floorError_abs s)
        (mul_le_mul (floorError_abs r) ht (abs_nonneg _) (by norm_num))
    _ = _ := by norm_num

private theorem abs_sub_le_sum (s t : ℝ) : |s - t| ≤ |s| + |t| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le s (-t)

/-- Rounding gives bounded errors, and the leading term varies at most linearly in the index. -/
private theorem approxQuad_delta_bound (a b c : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (hc : |c| ≤ 2) (n m : ℕ) (hd : 1 ≤ |(n : ℝ) - (m : ℝ)|) :
    |approxQuad b c n a - approxQuad b c m a| ≤ 22 * |(n : ℝ) - (m : ℝ)| := by
  have hab : |a - b| ≤ 4 := (abs_sub_le_sum a b).trans (by linarith)
  have hac : |a - c| ≤ 4 := (abs_sub_le_sum a c).trans (by linarith)
  have herr : |residual b c n a - residual b c m a| ≤ 6 :=
    (abs_sub_le_sum _ _).trans (by linarith [residual_bound b c n a ha, residual_bound b c m a ha])
  have he : approxQuad b c n a - approxQuad b c m a =
      ((n : ℝ) - (m : ℝ)) * (a - b) * (a - c) + (residual b c n a - residual b c m a) := by
    rw [approxQuad_eq, approxQuad_eq]
    ring
  rw [he]
  calc
    _ ≤ |((n : ℝ) - (m : ℝ)) * (a - b) * (a - c)| +
        |residual b c n a - residual b c m a| := abs_add_le _ _
    _ ≤ |(n : ℝ) - (m : ℝ)| * 4 * 4 + 6 := by
      rw [abs_mul, abs_mul]
      apply add_le_add _ herr
      gcongr
    _ ≤ _ := by linarith

private theorem approxQuad_sub (b c : ℝ) (n m : ℕ) (t : ℝ) :
    approxQuad b c n t - approxQuad b c m t =
      quad ((constCoeff b c n - constCoeff b c m : ℤ) : ℝ)
        ((linearCoeff b c n - linearCoeff b c m : ℤ) : ℝ)
        (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) t := by
  simp only [approxQuad, quad, Int.cast_sub, Int.cast_natCast]
  ring

end Mo251647

open Mo251647 in
/-- Round the two lower coefficients of n(t-b)(t-c) and evaluate at b and c. -/
theorem OMA.solution : type_of% @OMA.S_mo_251647.main := by
  obtain ⟨a, b, c, hroot, hsum, hprod, ha, hb, hc⟩ := cubic_roots
  have hsmall_b (n : ℕ) : |approxQuad b c n b| ≤ 3 := by
    simpa [approxQuad_eq] using residual_bound b c n b hb
  have hsmall_c (n : ℕ) : |approxQuad b c n c| ≤ 3 := by
    simpa [approxQuad_eq] using residual_bound b c n c hc
  refine ⟨66, fun n => 22 * approxQuad b c n b, fun n => approxQuad b c n c,
    by norm_num, ?_, ?_⟩
  · intro n
    change |22 * approxQuad b c n b| ≤ 66 ∧ |approxQuad b c n c| ≤ 66
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 22)]
    exact ⟨by linarith [hsmall_b n], (hsmall_c n).trans (by norm_num)⟩
  · intro n m hnm
    have hz : (n : ℤ) - (m : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
    have hd : 1 ≤ |(n : ℝ) - (m : ℝ)| := by
      simpa only [Int.cast_sub, Int.cast_natCast] using one_le_abs_intCast _ hz
    have hdpos : 0 < |(n : ℝ) - (m : ℝ)| := lt_of_lt_of_le zero_lt_one hd
    have hthird := approxQuad_delta_bound a b c ha hb hc n m hd
    have hnorm : 1 ≤ |approxQuad b c n a - approxQuad b c m a| *
        (|approxQuad b c n b - approxQuad b c m b| * |approxQuad b c n c - approxQuad b c m c|) := by
      simp only [approxQuad_sub]
      exact cubic_product_bound a b c _ _ _ hz hroot hsum hprod
    change 1 / |(n : ℝ) - (m : ℝ)| ≤ |22 * approxQuad b c n b - 22 * approxQuad b c m b| *
      |approxQuad b c n c - approxQuad b c m c|
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 22)]
    apply (div_le_iff₀ hdpos).2
    calc
      1 ≤ |approxQuad b c n a - approxQuad b c m a| *
          (|approxQuad b c n b - approxQuad b c m b| * |approxQuad b c n c - approxQuad b c m c|) := hnorm
      _ ≤ (22 * |(n : ℝ) - (m : ℝ)|) *
          (|approxQuad b c n b - approxQuad b c m b| * |approxQuad b c n c - approxQuad b c m c|) :=
        mul_le_mul_of_nonneg_right hthird (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by ring
