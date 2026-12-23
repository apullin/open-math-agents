import OMAStatements.S_mo_489805

-- Problem: mo-489805
-- Credit: @apullin
-- Coordinates from the comment on https://mathoverflow.net/questions/489805.
-- Doubling acts by squaring the primitive fifth root.

noncomputable section
namespace Eleven
open WeierstrassCurve WeierstrassCurve.Affine
open scoped ComplexConjugate

def E : WeierstrassCurve ℂ := ⟨0, -1, 1, -10, -20⟩

def X (z : ℂ) := -(8 + 11 * (z ^ 2 + z ^ 3)) / 5
def Y (z : ℂ) := -(8 + 11 * (z + 2 * z ^ 2 - z ^ 3)) / 5
def M (z : ℂ) := (-7 * z ^ 3 + z ^ 2 - 6 * z - 3) / 5

variable {z : ℂ}

lemma phi (h : IsPrimitiveRoot z 5) : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
  apply (mul_eq_zero.mp (show (z - 1) * (z ^ 4 + z ^ 3 + z ^ 2 + z + 1) = 0 by
    linear_combination h.pow_eq_one)).resolve_left
  exact sub_ne_zero.mpr (h.ne_one (by decide))

lemma elliptic : E.IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  norm_num [E, Δ, b₂, b₄, b₆, b₈]

lemma nonvertical (h : IsPrimitiveRoot z 5) :
    Y z ≠ E.toAffine.negY (X z) (Y z) := by
  have hinv : (Y z - E.toAffine.negY (X z) (Y z)) *
      ((-6 * z ^ 3 + 8 * z ^ 2 + 2 * z + 1) / 121) = 1 := by
    simp only [Y, negY, E, toAffine]
    linear_combination (-4 * (z - 2) * (3 * z - 7) / 55) * phi h
  intro he
  rw [sub_eq_zero.mpr he, zero_mul] at hinv
  exact zero_ne_one hinv

lemma ns (h : IsPrimitiveRoot z 5) : E.toAffine.Nonsingular (X z) (Y z) := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨?_, Or.inr (nonvertical h)⟩
  simp only [E, toAffine, X, Y]
  linear_combination (121 * (11 * z ^ 5 + 22 * z ^ 4 + 12 * z ^ 2 - 7 * z + 12) / 125) * phi h

def P (h : IsPrimitiveRoot z 5) : E.toAffine.Point := Point.some _ _ (ns h)

lemma square (h : IsPrimitiveRoot z 5) : IsPrimitiveRoot (z ^ 2) 5 :=
  h.pow_of_coprime 2 (by decide)

lemma tangent (h : IsPrimitiveRoot z 5) :
    E.toAffine.slope (X z) (X z) (Y z) (Y z) = M z := by
  rw [slope_of_Y_ne rfl (nonvertical h), div_eq_iff (sub_ne_zero.mpr (nonvertical h))]
  simp only [E, toAffine, negY, X, Y, M]
  linear_combination (11 * (47 * z ^ 2 - 11 * z - 1) / 25) * phi h

lemma double (h : IsPrimitiveRoot z 5) : 2 • P h = P (square h) := by
  rw [two_smul, P, P, Point.add_of_Y_ne (nonvertical h), Point.some.injEq, tangent h]
  have hx : E.toAffine.addX (X z) (X z) (M z) = X (z ^ 2) := by
    simp only [addX, E, toAffine, X, M]
    linear_combination (2 * (52 * z ^ 2 - 59 * z + 77) / 25) * phi h
  refine ⟨hx, ?_⟩
  rw [addY, negAddY, hx]
  simp only [negY, E, toAffine, X, Y, M]
  linear_combination (-11 * (7 * z ^ 5 - 8 * z ^ 4 + 14 * z ^ 3 - 13 * z ^ 2 - 5) / 25) * phi h

lemma fourthY (h : IsPrimitiveRoot z 5) : Y ((z ^ 2) ^ 2) = -Y z - 1 := by
  unfold Y
  linear_combination (11 * (z ^ 8 - z ^ 7 - 2 * z ^ 4 + 3 * z ^ 3 - z ^ 2 - 1) / 5) * phi h

lemma fourth (h : IsPrimitiveRoot z 5) : 4 • P h = -P h := by
  rw [show 4 = 2 * 2 by rfl, mul_smul, double, double, P, P, Point.neg_some, Point.some.injEq]
  constructor
  · unfold X
    linear_combination (-11 * z ^ 2 * (z - 1) * (z ^ 2 + z + 1) *
      (z ^ 3 - z ^ 2 + 1) / 5) * phi h
  · rw [fourthY h]
    simp [E, toAffine, negY]

lemma order_five (h : IsPrimitiveRoot z 5) : addOrderOf (P h) = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine addOrderOf_eq_prime ?_ (Point.some_ne_zero (ns h))
  rw [show 5 = 4 + 1 by rfl, add_smul, fourth, one_smul, neg_add_cancel]

lemma realY (h : IsPrimitiveRoot z 5) : (Y z + 1 / 2).re = 0 := by
  have hc : conj z = (z ^ 2) ^ 2 := by
    rw [← Complex.inv_eq_conj (h.norm'_eq_one (by decide)), inv_eq_of_mul_eq_one_right]
    convert h.pow_eq_one using 1
    ring
  have hy : conj (Y z) = -Y z - 1 := by
    rw [← fourthY h]
    simp [Y, hc, map_ofNat]
  have hr := congrArg Complex.re hy
  simp at hr
  norm_num
  linarith

lemma div_mem (S : Subalgebra ℚ ℂ) {a : ℂ} (ha : a ∈ S) (n : ℕ) : a / n ∈ S := by
  rw [div_eq_mul_inv]
  apply S.mul_mem ha
  simpa using S.algebraMap_mem (n : ℚ)⁻¹

lemma coords (z : ℂ) :
    X z ∈ Algebra.adjoin ℚ ({z} : Set ℂ) ∧ Y z ∈ Algebra.adjoin ℚ ({z} : Set ℂ) := by
  let S := Algebra.adjoin ℚ ({z} : Set ℂ)
  have hz : z ∈ S := Algebra.subset_adjoin (Set.mem_singleton z)
  unfold X Y
  constructor <;> rw [← Nat.cast_ofNat (n := 5)] <;> apply div_mem S <;>
    repeat' first | exact hz | apply S.neg_mem | apply S.add_mem | apply S.mul_mem |
      apply S.pow_mem | apply S.sub_mem | exact ofNat_mem S _

lemma x_mem_iff (h : IsPrimitiveRoot z 5) (S : Subalgebra ℚ ℂ) :
    X z ∈ S ↔ (Real.sqrt 5 : ℂ) ∈ S := by
  have hs : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hsq : ((10 * X z + 5) / 11) ^ 2 = (Real.sqrt 5 : ℂ) ^ 2 := by
    rw [hs]
    unfold X
    linear_combination (4 * (z ^ 2 + z - 1)) * phi h
  calc
    X z ∈ S ↔ (10 * X z + 5) / 11 ∈ S := by
      constructor
      · intro hx
        simpa only [Nat.cast_ofNat] using
          div_mem S (S.add_mem (S.mul_mem (ofNat_mem S 10) hx) (ofNat_mem S 5)) 11
      · intro hx
        have ht := div_mem S (S.sub_mem (S.mul_mem (ofNat_mem S 11) hx) (ofNat_mem S 5)) 10
        rw [Nat.cast_ofNat, show (11 * ((10 * X z + 5) / 11) - 5) / 10 = X z by ring] at ht
        exact ht
    _ ↔ (Real.sqrt 5 : ℂ) ∈ S := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e <;> simp [e]

lemma irrationalX (h : IsPrimitiveRoot z 5) : X z ∉ Set.range (algebraMap ℚ ℂ) := by
  intro hx
  obtain ⟨q, hq⟩ := (x_mem_iff h (Algebra.ofId ℚ ℂ).range).mp hx
  have hi : Irrational (Real.sqrt 5) := by
    simpa using (Nat.Prime.irrational_sqrt (p := 5) (by decide))
  apply hi.ne_rat q
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast]
  exact hq.symm

lemma multiple (h : IsPrimitiveRoot z 5) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) :
    ∃ w : ℂ, ∃ hw : IsPrimitiveRoot w 5, k • P h = P hw := by
  have hfour {w : ℂ} (hw : IsPrimitiveRoot w 5) :
      4 • P hw = P (square (square hw)) := by
    rw [show 4 = 2 * 2 by rfl, mul_smul, double, double]
  interval_cases k
  · exact ⟨_, h, one_smul _ _⟩
  · exact ⟨_, square h, double h⟩
  · refine ⟨_, square (square (square h)), ?_⟩
    rw [← hfour (square h), fourth (square h), ← double h]
    apply eq_neg_of_add_eq_zero_left
    rw [← add_smul, show 3 + 2 = 5 by rfl, ← order_five h]
    exact addOrderOf_nsmul_eq_zero _
  · exact ⟨_, _, hfour h⟩

end Eleven
end

open Eleven in
theorem OMA.solution : type_of% @OMA.S_mo_489805.main := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have h : IsPrimitiveRoot z 5 := by
    simpa [z] using Complex.isPrimitiveRoot_exp 5 (by decide)
  refine ⟨elliptic, ns h, order_five h, (coords z).1, (coords z).2, irrationalX h, ?_⟩
  intro k hk hk'
  obtain ⟨w, hw, he⟩ := multiple h k hk hk'
  refine ⟨X w, Y w, ns hw, he, ?_, irrationalX hw, realY hw⟩
  exact (x_mem_iff hw _).mpr (Algebra.subset_adjoin (Set.mem_singleton _))
