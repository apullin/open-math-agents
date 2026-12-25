import OMAStatements.S_mo_332837

-- Problem: mo-332837
-- Credit: @apullin

open OMA.S_mo_332837

private lemma mob_difference {F : Type} [Field F] (p q r s u v : F)
    (hu : r * u + s ≠ 0) (hv : r * v + s ≠ 0) :
    mob p q r s u - mob p q r s v =
      (p * s - q * r) * (u - v) / ((r * u + s) * (r * v + s)) := by
  unfold mob
  rw [div_sub_div _ _ hu hv]
  ring

private lemma mob_invariance {F : Type} [Field F] (p q r s a b c d : F)
    (hdet : p * s - q * r ≠ 0)
    (ha : r * a + s ≠ 0) (hb : r * b + s ≠ 0)
    (hc : r * c + s ≠ 0) (hd : r * d + s ≠ 0)
    (had : a ≠ d) (hbc : b ≠ c) :
    cr (mob p q r s a) (mob p q r s b) (mob p q r s c) (mob p q r s d) = cr a b c d := by
  unfold cr
  rw [mob_difference _ _ _ _ _ _ ha hc, mob_difference _ _ _ _ _ _ hb hd,
      mob_difference _ _ _ _ _ _ ha hd, mob_difference _ _ _ _ _ _ hb hc]
  field_simp [sub_ne_zero.mpr had, sub_ne_zero.mpr hbc] <;> ring

private lemma cr_normal {F : Type} [Field F] {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    cr 0 1 x y = ((1 - x⁻¹) / (1 - y⁻¹))⁻¹ := by
  rw [inv_div, ← one_div x, ← one_div y, one_sub_div hx, one_sub_div hy,
      div_eq_mul_inv, inv_div, div_mul_div_comm]
  unfold cr
  congr 1 <;> ring

-- The final two arguments exchange places and both invert.
private lemma normalize_cocycle {F A : Type} [Field F] [AddCommGroup A]
    (D : F → A) (hi : ∀ z : F, z ≠ 0 → D z⁻¹ = -D z)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    D (crInf 0 1 x) - D (crInf 0 1 y) + D (crInf 0 x y) -
      D (crInf 1 x y) + D (cr 0 1 x y) =
    D x - D y + D (y / x) - D ((1 - x⁻¹) / (1 - y⁻¹)) + D ((1 - x) / (1 - y)) := by
  have hu : (1 - x⁻¹) / (1 - y⁻¹) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (inv_ne_one.mpr hx1).symm)
      (sub_ne_zero.mpr (inv_ne_one.mpr hy1).symm)
  have hv : (1 - x) / (1 - y) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hx1.symm) (sub_ne_zero.mpr hy1.symm)
  rw [cr_normal hx hy, hi _ hu, show crInf 1 x y = ((1 - x) / (1 - y))⁻¹ by
        rw [inv_div]; rfl, hi _ hv]
  simp only [crInf, zero_sub, neg_div_neg_eq, div_one]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_332837.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ p q r s a b c d
    exact mob_invariance p q r s a b c d
  · intro F A _ _ D hi
    unfold FiveTerm
    refine forall_congr' fun x => forall_congr' fun y => ?_
    refine forall_congr' fun hx => forall_congr' fun hy => ?_
    refine forall_congr' fun hx1 => forall_congr' fun hy1 => ?_
    rw [normalize_cocycle D hi hx hy hx1 hy1]
  · intro F A ι _ _ S f D h x y hx hy hx1 hy1 hxy
    dsimp only
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun g hg => h g hg x y hx hy hx1 hy1 hxy
