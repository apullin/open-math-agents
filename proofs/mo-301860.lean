import OMAStatements.S_mo_301860

-- Problem: mo-301860
-- Credit: @apullin

/-
Source: https://mathoverflow.net/questions/301860

As Max Alekseyev observes there, the prescribed sums become the odd
coefficients of (1 + X) P. After rescaling, they converge to 1 / (3k + 2)!.
An inequality for negative linear factors passes to the entire limit F
and forces Gaussian decay of F(-t³).

The recurrence on the odd coefficients makes an integral transform of F
produce an odd entire residual bounded on the real axis. The strip form
of Phragmén–Lindelöf and Liouville make the residual zero. Comparing
moments on the negative axis then forces the constant and all the even
coefficients of F to vanish, contradicting its decay and first coefficient.
-/


open Polynomial Filter Set
open scoped Topology

namespace Mo301860

theorem coeff_X_add_one_mul (p : Polynomial ℝ) (k : ℕ) :
    ((X + 1) * p).coeff (k + 1) = p.coeff k + p.coeff (k + 1) := by
  rw [add_mul, coeff_add, coeff_X_mul, one_mul]

theorem scalar_log_estimate {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1 / 4) :
    Real.log (1 - 4 * d) + 16 * Real.log (1 + (361 / 216 : ℝ) * d)
      ≤ 8 * Real.log (1 + (9604 / 3375 : ℝ) * d) := by
  let c : ℝ := 361 / 216
  let e : ℝ := 9604 / 3375
  let f : ℝ → ℝ := fun x =>
    Real.log (1 - 4 * x) + 16 * Real.log (1 + c * x) - 8 * Real.log (1 + e * x)
  have deriv_f (x : ℝ) (hx : x ∈ Icc 0 d) :
      HasDerivAt f (-4 / (1 - 4 * x) + 16 * (c / (1 + c * x)) -
        8 * (e / (1 + e * x))) x := by
    have h0 : (1 - 4 * x) ≠ 0 := by linarith [hx.2]
    have hc : (1 + c * x) ≠ 0 := by
      dsimp [c]
      linarith [hx.1]
    have he : (1 + e * x) ≠ 0 := by
      dsimp [e]
      linarith [hx.1]
    have h1 : HasDerivAt (fun y : ℝ => 1 - 4 * y) (-4) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (4 : ℝ)).const_sub (1 : ℝ)
    have h2 (a : ℝ) : HasDerivAt (fun y : ℝ => 1 + a * y) a x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul a).const_add (1 : ℝ)
    exact (((h1.log h0).add ((h2 c).log hc |>.const_mul 16)).sub
      ((h2 e).log he |>.const_mul 8))
  have hanti : AntitoneOn f (Icc 0 d) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 d)
    · exact fun x hx => (deriv_f x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (deriv_f x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(deriv_f x hx').deriv]
      have p : 0 < 1 - 4 * x := by linarith [hx'.2]
      have q : 0 < 1 + c * x := by
        dsimp [c]
        linarith [hx'.1]
      have r : 0 < 1 + e * x := by
        dsimp [e]
        linarith [hx'.1]
      have heq :
          (-4 / (1 - 4 * x) + 16 * (c / (1 + c * x)) -
              8 * (e / (1 + e * x))) * ((1 - 4 * x) * (1 + c * x) * (1 + e * x)) =
            -4 * (1 + c * x) * (1 + e * x) +
              16 * c * (1 - 4 * x) * (1 + e * x) -
              8 * e * (1 - 4 * x) * (1 + c * x) := by
        have q' : 1 + x * c ≠ 0 := by simpa [mul_comm] using q.ne'
        have r' : 1 + x * e ≠ 0 := by simpa [mul_comm] using r.ne'
        field_simp [p.ne', q.ne', r.ne', q', r']
      apply nonpos_of_mul_nonpos_left _ (show 0 < (1 - 4 * x) * (1 + c * x) * (1 + e * x) by positivity)
      rw [heq]
      dsimp [c, e]
      nlinarith [sq_nonneg (x - (742961 / 62406792 : ℝ))]
  have h := hanti (show 0 ∈ Icc 0 d from ⟨le_rfl, hd⟩)
    (show d ∈ Icc 0 d from ⟨hd, le_rfl⟩) hd
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at h
  exact sub_nonpos.mp h

theorem scalar_estimate {u : ℝ} (hu : 0 ≤ u) :
    |1 - u| * ((1 + (27 / 8 : ℝ) * u) * (1 + (8 / 27 : ℝ) * u)) ^ 8 ≤
      (1 + u) ^ 9 * ((1 + (125 / 27 : ℝ) * u) * (1 + (27 / 125 : ℝ) * u)) ^ 4 := by
  let d : ℝ := u / (1 + u) ^ 2
  have hp : 0 < 1 + u := by positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have h1 : 1 - 4 * d = (|1 - u| / (1 + u)) ^ 2 := by
    rw [div_pow, sq_abs]
    dsimp [d]
    field_simp
    ring
  have hd' : d ≤ 1 / 4 := by nlinarith [sq_nonneg (|1 - u| / (1 + u))]
  have h2 : 1 + (361 / 216 : ℝ) * d =
      ((1 + (27 / 8 : ℝ) * u) * (1 + (8 / 27 : ℝ) * u)) / (1 + u) ^ 2 := by
    dsimp [d]
    field_simp
    ring
  have h3 : 1 + (9604 / 3375 : ℝ) * d =
      ((1 + (125 / 27 : ℝ) * u) * (1 + (27 / 125 : ℝ) * u)) / (1 + u) ^ 2 := by
    dsimp [d]
    field_simp
    ring
  have hsq : (1 - 4 * d) * (1 + (361 / 216 : ℝ) * d) ^ 16 ≤
      (1 + (9604 / 3375 : ℝ) * d) ^ 8 := by
    rcases hd'.lt_or_eq with hh | hh
    · have h0 : 0 < 1 - 4 * d := by linarith
      have h2p : 0 < 1 + (361 / 216 : ℝ) * d := by positivity
      have h3p : 0 < 1 + (9604 / 3375 : ℝ) * d := by positivity
      apply (Real.log_le_log_iff (mul_pos h0 (pow_pos h2p _)) (pow_pos h3p _)).mp
      rw [Real.log_mul h0.ne' (pow_ne_zero _ h2p.ne'), Real.log_pow, Real.log_pow]
      exact scalar_log_estimate hd hh
    · rw [hh]
      norm_num
  let A := (1 + (27 / 8 : ℝ) * u) * (1 + (8 / 27 : ℝ) * u)
  let B := (1 + (125 / 27 : ℝ) * u) * (1 + (27 / 125 : ℝ) * u)
  have hnorm : (|1 - u| / (1 + u)) * (A / (1 + u) ^ 2) ^ 8 ≤
      (B / (1 + u) ^ 2) ^ 4 := by
    have hnq : 0 ≤ (B / (1 + u) ^ 2) ^ 4 := by dsimp [B]; positivity
    apply le_of_sq_le_sq _ hnq
    rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [h1, h2, h3] at hsq
    exact hsq
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_mul, ← pow_mul] at hnorm
  rw [show (1 + u) * (1 + u) ^ (2 * 8) = (1 + u) ^ 17 by ring] at hnorm
  change |1 - u| * A ^ 8 ≤ (1 + u) ^ 9 * B ^ 4
  have h := (div_le_div_iff₀ (pow_pos hp 17) (pow_pos hp 8)).mp hnorm
  apply (mul_le_mul_iff_of_pos_right (pow_pos hp 8)).mp
  calc
    (|1 - u| * A ^ 8) * (1 + u) ^ 8 ≤ B ^ 4 * (1 + u) ^ 17 := h
    _ = ((1 + u) ^ 9 * B ^ 4) * (1 + u) ^ 8 := by ring

theorem factor_estimate {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    |(-r) + p| * (((27 / 8 : ℝ) * r + p) * ((8 / 27 : ℝ) * r + p)) ^ 8 ≤
      (r + p) ^ 9 * (((125 / 27 : ℝ) * r + p) * ((27 / 125 : ℝ) * r + p)) ^ 4 := by
  have h := scalar_estimate (div_nonneg hr hp.le)
  have hp0 := hp.ne'
  have hx (c : ℝ) : 1 + c * (r / p) = (c * r + p) / p := by field_simp; ring
  have hy : |1 - r / p| = |(-r) + p| / p := by
    have heq : 1 - r / p = ((-r) + p) / p := by field_simp; ring
    rw [heq, abs_div, abs_of_pos hp]
  have hz : 1 + r / p = (r + p) / p := by field_simp; ring
  rw [hy, hx, hx, hx, hx, hz] at h
  simp only [div_pow, div_mul_div_comm] at h
  rw [show p * (p * p)^8 = p^17 by ring, show p^9 * (p * p)^4 = p^17 by ring] at h
  exact (div_le_div_iff_of_pos_right (pow_pos hp 17)).mp h

theorem nonnegative_coeff_eval_pos {p : Polynomial ℝ}
    (hn : ∀ j, 0 ≤ p.coeff j) (h0 : 0 < p.coeff 0) {x : ℝ} (hx : 0 ≤ x) :
    0 < p.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  apply lt_of_lt_of_le h0
  rw [← mul_one (p.coeff 0), ← pow_zero x]
  exact Finset.single_le_sum (fun i _ => mul_nonneg (hn i) (pow_nonneg hx i)) (by simp)

theorem roots_neg {p : Polynomial ℝ}
    (hn : ∀ j, 0 ≤ p.coeff j) (h0 : 0 < p.coeff 0) :
    ∀ a ∈ p.roots, a < 0 := by
  intro a ha
  by_contra! hh
  have h := nonnegative_coeff_eval_pos hn h0 hh
  exact h.ne' (isRoot_of_mem_roots ha)

theorem coeff_pos_and_logConcave_prod (L : List ℝ) (hL : ∀ r ∈ L, 0 < r) :
    let p : Polynomial ℝ := (L.map (fun r => X + C r)).prod
    (∀ j, 0 ≤ p.coeff j) ∧ (∀ j ≤ L.length, 0 < p.coeff j) ∧
      (∀ j > L.length, p.coeff j = 0) ∧
      ∀ j, p.coeff j * p.coeff (j + 2) ≤ p.coeff (j + 1) ^ 2 := by
  induction L with
  | nil =>
    dsimp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      simp [coeff_one]
      split <;> norm_num
    · intro j hj
      interval_cases j
      simp
    · intro j hj
      simp [coeff_one, Nat.ne_of_gt hj]
    · intro j
      simp [coeff_one]
  | cons r L ih =>
    obtain ⟨h₀, h₁, h₂, h₃⟩ := ih (fun x hx => hL x (by simp [hx]))
    have hr : 0 < r := hL r (by simp)
    let p : Polynomial ℝ := (L.map (fun r => X + C r)).prod
    let q : Polynomial ℝ := (X + C r) * p
    change (∀ j, 0 ≤ q.coeff j) ∧ (∀ j ≤ L.length + 1, 0 < q.coeff j) ∧
      (∀ j > L.length + 1, q.coeff j = 0) ∧
      ∀ j, q.coeff j * q.coeff (j + 2) ≤ q.coeff (j + 1) ^ 2
    have q0 : q.coeff 0 = r * p.coeff 0 := by simp [q, add_mul, coeff_add]
    have qs (j : ℕ) : q.coeff (j + 1) = p.coeff j + r * p.coeff (j + 1) := by
      simp [q, add_mul, coeff_add, coeff_C_mul]
    have hcross (j : ℕ) : p.coeff j * p.coeff (j + 3) ≤
        p.coeff (j + 1) * p.coeff (j + 2) := by
      by_cases hh : j + 3 ≤ L.length
      · have hh₁ : 0 < p.coeff (j + 1) := h₁ _ (by omega)
        have hh₂ : 0 < p.coeff (j + 2) := h₁ _ (by omega)
        have hab := mul_le_mul (h₃ j) (h₃ (j + 1)) (mul_nonneg (h₀ _) (h₀ _)) (sq_nonneg _)
        have heq₁ : (p.coeff j * p.coeff (j + 2)) * (p.coeff (j + 1) * p.coeff (j + 3)) =
            (p.coeff j * p.coeff (j + 3)) * (p.coeff (j + 1) * p.coeff (j + 2)) := by ring
        have heq₂ : p.coeff (j + 1) ^ 2 * p.coeff (j + 2) ^ 2 =
            (p.coeff (j + 1) * p.coeff (j + 2)) * (p.coeff (j + 1) * p.coeff (j + 2)) := by ring
        change (p.coeff j * p.coeff (j + 2)) * (p.coeff (j + 1) * p.coeff (j + 3)) ≤ _ at hab
        rw [heq₁, heq₂] at hab
        exact (mul_le_mul_iff_of_pos_right (mul_pos hh₁ hh₂)).mp hab
      · rw [h₂ (j + 3) (by omega), mul_zero]
        exact mul_nonneg (h₀ _) (h₀ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (_ | j)
      · rw [q0]
        exact mul_nonneg hr.le (h₀ _)
      · rw [qs]
        exact add_nonneg (h₀ _) (mul_nonneg hr.le (h₀ _))
    · rintro (_ | j) hj
      · rw [q0]
        exact mul_pos hr (h₁ _ (by omega))
      · rw [qs]
        exact add_pos_of_pos_of_nonneg (h₁ _ (by omega)) (mul_nonneg hr.le (h₀ _))
    · rintro (_ | j) hj
      · omega
      · rw [qs, h₂ j (by omega), h₂ (j + 1) (by omega), mul_zero, add_zero]
    · rintro (_ | j)
      · rw [q0, qs 0, qs 1]
        have h := mul_le_mul_of_nonneg_left (h₃ 0) (sq_nonneg r)
        change r ^ 2 * (p.coeff 0 * p.coeff 2) ≤ r ^ 2 * p.coeff 1 ^ 2 at h
        nlinarith [sq_nonneg (p.coeff 0), mul_nonneg hr.le (mul_nonneg (h₀ 0) (h₀ 1))]
      · rw [qs j, qs (j + 1), qs (j + 2)]
        have h := mul_le_mul_of_nonneg_left (h₃ (j + 1)) (sq_nonneg r)
        have hh := mul_le_mul_of_nonneg_left (hcross j) hr.le
        change r ^ 2 * (p.coeff (j + 1) * p.coeff (j + 3)) ≤ r ^ 2 * p.coeff (j + 2) ^ 2 at h
        have hh0 : p.coeff j * p.coeff (j + 2) ≤ p.coeff (j + 1) ^ 2 := h₃ j
        nlinarith only [h, hh, hh0]


def EvalEstimate (f : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r →
    |f (-r)| * (f ((27 / 8 : ℝ) * r) * f ((8 / 27 : ℝ) * r)) ^ 8 ≤
      f r ^ 9 * (f ((125 / 27 : ℝ) * r) * f ((27 / 125 : ℝ) * r)) ^ 4

theorem EvalEstimate.const (a : ℝ) (ha : 0 ≤ a) :
    EvalEstimate (fun _ => a) := by
  intro r hr
  rw [abs_of_nonneg ha]
  ring_nf
  rfl

theorem EvalEstimate.mul {f g : ℝ → ℝ} (hf : EvalEstimate f) (hg : EvalEstimate g)
    (hf₀ : ∀ x, 0 ≤ x → 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ x → 0 ≤ g x) :
    EvalEstimate (fun x => f x * g x) := by
  intro r hr
  have h := mul_le_mul (hf r hr) (hg r hr)
    (show 0 ≤ |g (-r)| * (g ((27 / 8 : ℝ) * r) * g ((8 / 27 : ℝ) * r)) ^ 8 by
      exact mul_nonneg (abs_nonneg _) (pow_nonneg (mul_nonneg (hg₀ _ (by positivity))
        (hg₀ _ (by positivity))) _))
    (show 0 ≤ f r ^ 9 * (f ((125 / 27 : ℝ) * r) * f ((27 / 125 : ℝ) * r)) ^ 4 by
      exact mul_nonneg (pow_nonneg (hf₀ _ hr) _) (pow_nonneg
        (mul_nonneg (hf₀ _ (by positivity)) (hf₀ _ (by positivity))) _))
  rw [abs_mul]
  ring_nf at h ⊢
  exact h

theorem EvalEstimate.scale {f : ℝ → ℝ} (hf : EvalEstimate f) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf₀ : ∀ x, 0 ≤ x → 0 ≤ f x) :
    EvalEstimate (fun r => a * f (b * r)) := by
  apply (EvalEstimate.const a ha).mul _ (fun _ _ => ha) (fun _ hx => hf₀ _ (mul_nonneg hb hx))
  intro r hr
  simpa only [mul_neg, mul_left_comm b] using hf (b * r) (mul_nonneg hb hr)

theorem split_list_factors {p : Polynomial ℝ} (hp : p.Splits)
    (hn : ∀ j, 0 ≤ p.coeff j) (h0 : 0 < p.coeff 0) :
    ∃ L : List ℝ, (∀ r ∈ L, 0 < r) ∧
      p = C p.leadingCoeff * (L.map (fun r => X + C r)).prod := by
  classical
  refine ⟨p.roots.toList.map Neg.neg, ?_, ?_⟩
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact neg_pos.mpr (roots_neg hn h0 _ (by simpa using ht))
  · conv_lhs => rw [hp.eq_prod_roots]
    congr 1
    rw [List.map_map]
    have h : (fun x : ℝ => X - C x) = (fun x : ℝ => X + C (-x)) := by
      funext x
      simp [sub_eq_add_neg]
    rw [h]
    change _ = ((p.roots.toList.map (fun x : ℝ => X + C (-x)) : List (Polynomial ℝ))).prod
    simp

theorem split_logConcave {p : Polynomial ℝ} (hp : p.Splits)
    (hn : ∀ j, 0 ≤ p.coeff j) (h0 : 0 < p.coeff 0) (j : ℕ) :
    p.coeff j * p.coeff (j + 2) ≤ p.coeff (j + 1) ^ 2 := by
  obtain ⟨L, hL, heq⟩ := split_list_factors hp hn h0
  have h := (coeff_pos_and_logConcave_prod L hL).2.2.2 j
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg p.leadingCoeff)
  conv_lhs => rw [heq]
  conv_rhs => rw [heq]
  simp only [coeff_C_mul]
  ring_nf at hh ⊢
  exact hh

theorem split_eval_estimate {p : Polynomial ℝ} (hp : p.Splits)
    (hn : ∀ j, 0 ≤ p.coeff j) (h0 : 0 < p.coeff 0) : EvalEstimate p.eval := by
  obtain ⟨L, hL, heq⟩ := split_list_factors hp hn h0
  have hlist (M : List ℝ) (hM : ∀ r ∈ M, 0 < r) :
      (∀ x, 0 ≤ x → 0 ≤ ((M.map (fun r => X + C r)).prod : Polynomial ℝ).eval x) ∧
        EvalEstimate (((M.map (fun r => X + C r)).prod : Polynomial ℝ).eval) := by
    induction M with
    | nil =>
      simp only [List.map_nil, List.prod_nil, eval_one]
      exact ⟨fun _ _ => zero_le_one, EvalEstimate.const 1 zero_le_one⟩
    | cons r M ih =>
      have hr : 0 < r := hM r (by simp)
      obtain ⟨hnm, hem⟩ := ih fun t ht => hM t (by simp [ht])
      simp only [List.map_cons, List.prod_cons, eval_mul, eval_add, eval_X, eval_C]
      refine ⟨fun x hx => mul_nonneg (add_nonneg hx hr.le) (hnm x hx), ?_⟩
      have hfactor : EvalEstimate (fun x => x + r) := fun _ hx => factor_estimate hr hx
      exact EvalEstimate.mul hfactor hem (fun x hx => add_nonneg hx hr.le) hnm
  obtain ⟨hl₀, hl⟩ := hlist L hL
  have hc : 0 ≤ p.leadingCoeff := hn _
  conv => enter [1]; rw [heq]
  simp only [eval_mul, eval_C]
  exact (EvalEstimate.const _ hc).mul hl (fun _ _ => hc) hl₀

end Mo301860


open Polynomial Filter Set
open scoped Topology Nat

namespace Mo301860

def block (m k : ℕ) : ℝ :=
  (m.choose (3 * k) : ℝ) + (m.choose (3 * k + 1) : ℝ) + (m.choose (3 * k + 2) : ℝ)

theorem choose_step (m j : ℕ) : m.choose (j + 1) ≤ m * m.choose j := by
  calc
    m.choose (j + 1) ≤ m.choose (j + 1) * (j + 1) := by
      simpa using Nat.mul_le_mul_left (m.choose (j+1)) (show 1 ≤ j + 1 by omega)
    _ = m.choose j * (m - j) := Nat.choose_succ_right_eq m j
    _ ≤ m * m.choose j := by rw [mul_comm m]; gcongr; exact Nat.sub_le _ _

theorem choose_three (m j : ℕ) :
    (m.choose (j + 3) : ℝ) ≤ (m : ℝ) ^ 3 * (m.choose j : ℝ) := by
  have h0 : (m.choose (j+1) : ℝ) ≤ (m : ℝ) * (m.choose j : ℝ) := by exact_mod_cast choose_step m j
  have h1 : (m.choose (j+2) : ℝ) ≤ (m : ℝ) * (m.choose (j+1) : ℝ) := by
    exact_mod_cast choose_step m (j+1)
  have h2 : (m.choose (j+3) : ℝ) ≤ (m : ℝ) * (m.choose (j+2) : ℝ) := by
    exact_mod_cast choose_step m (j+2)
  calc
    _ ≤ (m : ℝ) * ((m : ℝ) * ((m : ℝ) * (m.choose j : ℝ))) :=
      h2.trans (mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
    _ = _ := by ring

theorem block_step (m k : ℕ) : block m (k+1) ≤ (m : ℝ)^3 * block m k := by
  unfold block
  have h0 := choose_three m (3 * k)
  have h1 := choose_three m (3 * k + 1)
  have h2 := choose_three m (3 * k + 2)
  have e0 : 3 * (k+1) = 3*k+3 := by omega
  have e1 : 3 * (k+1)+1 = (3*k+1)+3 := by omega
  have e2 : 3 * (k+1)+2 = (3*k+2)+3 := by omega
  rw [e1, e2, e0]
  linarith

theorem cast_descFactorial_div_tendsto (j : ℕ) :
    Tendsto (fun m : ℕ => (m.descFactorial j : ℝ) / (m : ℝ)^j) atTop (𝓝 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht : Tendsto (fun m : ℕ => (j : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      Filter.Tendsto.const_div_atTop tendsto_natCast_atTop_atTop _
    have ht' : Tendsto (fun m : ℕ => ((m - j : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      have he := tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht
      simp only [sub_zero] at he
      refine he.congr' ?_
      filter_upwards [eventually_ge_atTop (j+1)] with m hm
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      rw [Nat.cast_sub (by omega : j ≤ m)]
      field_simp
    simpa only [one_mul, div_mul_div_comm, ← pow_succ', Nat.descFactorial_succ, Nat.cast_mul]
      using ht'.mul ih

theorem cast_choose_div_tendsto (j : ℕ) :
    Tendsto (fun m : ℕ => (m.choose j : ℝ) / (m : ℝ)^j) atTop (𝓝 (1 / (Nat.factorial j : ℝ))) := by
  apply ((cast_descFactorial_div_tendsto j).div_const (Nat.factorial j : ℝ)).congr
  intro m
  have h : (m.descFactorial j : ℝ) = (Nat.factorial j : ℝ) * (m.choose j : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m j
  rw [h]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (Nat.factorial j : ℝ) ≠ 0)]

theorem block_div_tendsto (k : ℕ) :
    Tendsto (fun m : ℕ => block m k / (m : ℝ)^(3*k+2)) atTop
      (𝓝 (1 / ((3*k+2)! : ℝ))) := by
  have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop tendsto_natCast_atTop_atTop _
  have h1 := (cast_choose_div_tendsto (3*k)).mul (h0.pow 2)
  have h2 := (cast_choose_div_tendsto (3*k+1)).mul h0
  have ht := (h1.add h2).add (cast_choose_div_tendsto (3*k+2))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  dsimp [block]
  simp only [one_div_pow, div_mul_div_comm, mul_one, ← pow_add, add_div]
  rfl

theorem block_div_bound (m k : ℕ) (hm : 1 ≤ m) :
    block m k / (m : ℝ)^(3*k+2) ≤ 3 / ((3*k)! : ℝ) := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hmono (a b : ℕ) (hab : a ≤ b) : (Nat.factorial a : ℝ) ≤ (Nat.factorial b : ℝ) := by
    exact_mod_cast Nat.factorial_le hab
  have hterm (j : ℕ) (hj0 : 3*k ≤ j) (hj1 : j ≤ 3*k+2) :
      (m.choose j : ℝ) / (m : ℝ)^(3*k+2) ≤ 1 / ((3*k)! : ℝ) := by
    have hp : (m : ℝ)^j ≤ (m : ℝ)^(3*k+2) := pow_le_pow_right₀ hm' hj1
    apply (div_le_iff₀ (pow_pos hm0 _)).mpr
    calc
      (m.choose j : ℝ) ≤ (m : ℝ)^j / (Nat.factorial j : ℝ) := Nat.choose_le_pow_div _ _
      _ ≤ (m : ℝ)^(3*k+2) / ((3*k)! : ℝ) := by
        exact (div_le_div_of_nonneg_right hp (by positivity : 0 ≤ (Nat.factorial j : ℝ))).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (hmono _ _ hj0))
      _ = (1 / ((3*k)! : ℝ)) * (m : ℝ)^(3*k+2) := by ring
  unfold block
  rw [add_div, add_div]
  have h := add_le_add (add_le_add (hterm (3*k) (by omega) (by omega))
      (hterm (3*k+1) (by omega) (by omega))) (hterm (3*k+2) (by omega) (by omega))
  refine h.trans_eq ?_
  ring

end Mo301860


open Filter Set
open scoped Topology

namespace Mo301860

theorem lc_declines {a : ℕ → ℝ} (hpos : ∀ i j, i ≤ j → 0 < a j → 0 < a i)
    (hn : ∀ i, 0 ≤ a i) (hlc : ∀ i, a i * a (i+2) ≤ a (i+1)^2)
    (j : ℕ) (h : a (j+2) ≤ a j) : a (j+3) ≤ a (j+2) := by
  by_contra! hh
  have h₃ : 0 < a (j+3) := (hn _).trans_lt hh
  have h₂ : 0 < a (j+2) := hpos _ _ (by omega) h₃
  have h₁ : a (j+1) < a (j+2) := by
    by_contra! hh₁
    have h4 := mul_lt_mul_of_pos_left hh h₂
    have h5 := mul_le_mul_of_nonneg_right hh₁ h₃.le
    nlinarith only [hlc (j+1), h4, h5]
  have h₀ : a j < a (j+1) := by
    by_contra! hh₀
    have hp : 0 < a (j+1) := hpos _ _ (by omega) h₃
    have h4 := mul_lt_mul_of_pos_left h₁ hp
    have h5 := mul_le_mul_of_nonneg_right hh₀ h₂.le
    nlinarith only [hlc j, h4, h5]
  linarith

theorem lc_low_bound {a : ℕ → ℝ} (hn : ∀ k, 0 ≤ a k)
    (hlc : ∀ k, a k * a (k+2) ≤ a (k+1)^2) (i : ℕ)
    (h1 : (1/100000 : ℝ) ≤ a (i+1)) (h3 : (1/100000 : ℝ) ≤ a (i+3))
    (hu : a (i+1) ≤ 3) : a i ≤ 90000000000 := by
  have hp : (1/100000 : ℝ)^2 ≤ a (i+1)*a (i+3) :=
    by rw [pow_two]; exact mul_le_mul h1 h3 (by norm_num) (hn _)
  have h2 : (1/10000000000 : ℝ) ≤ a (i+2) := by
    by_contra! ht
    have hm := mul_le_mul_of_nonneg_right (show a (i+2) ≤ 1 by linarith) (hn (i+2))
    nlinarith only [hp, hlc (i+1), hm, ht]
  have hx := mul_le_mul_of_nonneg_left h2 (hn i)
  have hy := pow_le_pow_left₀ (hn (i+1)) hu 2
  nlinarith only [hlc i, hx, hy]

noncomputable def coeffEnvelope (j : ℕ) : ℝ := 90000000000 / (Nat.factorial (j-4) : ℝ)

theorem summable_envelope (r : ℝ) :
    Summable (fun j => coeffEnvelope j * r ^ j) := by
  rw [← summable_nat_add_iff 4]
  have h := (Real.summable_pow_div_factorial r).mul_left (90000000000 * r^4)
  apply h.congr
  intro j
  simp only [coeffEnvelope, Nat.add_sub_cancel, pow_add]
  ring

theorem compact_coefficients {A : ℕ → ℕ → ℝ}
    (hn : ∀ n j, 0 ≤ A n j)
    (hp : ∀ n i j, i ≤ j → 0 < A n j → 0 < A n i)
    (hlc : ∀ n j, A n j * A n (j+2) ≤ (A n (j+1))^2)
    (hstep : ∀ n k, A n (2*(k+1)+1) ≤ A n (2*k+1))
    (hbound : ∀ n k, A n (2*k+1) ≤ 3 / (Nat.factorial (3*k) : ℝ))
    (hlim : ∀ k, Tendsto (fun n => A n (2*k+1)) atTop (𝓝 (1 / (Nat.factorial (3*k+2) : ℝ)))) :
    ∃ a : ℕ → ℝ, ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
      (∀ j, 0 ≤ a j) ∧ (∀ j, a j ≤ coeffEnvelope j) ∧
      (∀ j, Tendsto (fun n => A (subseq n) j) atTop (𝓝 (a j))) ∧
      (∀ k, a (2*k+1) = 1 / (Nat.factorial (3*k+2) : ℝ)) ∧
      (∀ k, a (2*k+4) ≤ a (2*k+3)) ∧
      (∀ᶠ n in atTop, ∀ j, A n j ≤ coeffEnvelope j) := by
  have hdec (n k : ℕ) : A n (2*k+4) ≤ A n (2*k+3) := by
    have h := lc_declines (hp n) (hn n) (hlc n) (2*k+1)
      (by simpa [Nat.mul_add] using hstep n k)
    exact h
  have hlow0 : ∀ᶠ n in atTop, (1/100000:ℝ) ≤ A n 1 :=
    ((hlim 0).eventually (eventually_ge_nhds (by norm_num [Nat.factorial] : (1/100000:ℝ) < 1 / (Nat.factorial (3*0+2) : ℝ))))
  have hlow1 : ∀ᶠ n in atTop, (1/100000:ℝ) ≤ A n 3 :=
    ((hlim 1).eventually (eventually_ge_nhds (by norm_num [Nat.factorial] : (1/100000:ℝ) < 1 / (Nat.factorial (3*1+2) : ℝ))))
  have hlow2 : ∀ᶠ n in atTop, (1/100000:ℝ) ≤ A n 5 :=
    ((hlim 2).eventually (eventually_ge_nhds (by norm_num [Nat.factorial] : (1/100000:ℝ) < 1 / (Nat.factorial (3*2+2) : ℝ))))
  have oddEnvelope (n k : ℕ) : A n (2*k+1) ≤ coeffEnvelope (2*k+1) := by
    apply (hbound n k).trans
    unfold coeffEnvelope
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (show (Nat.factorial (2*k+1-4) : ℝ) ≤ (Nat.factorial (3*k) : ℝ) by
        exact_mod_cast Nat.factorial_le (by omega : 2*k+1-4 ≤ 3*k))).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hev : ∀ᶠ n in atTop, ∀ j, A n j ≤ coeffEnvelope j := by
    filter_upwards [hlow0, hlow1, hlow2] with n h0 h1 h2
    intro j
    rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · rcases k with (_ | _ | k)
      · have hj : j = 0 := by omega
        subst j
        have h := lc_low_bound (hn n) (hlc n) 0 h0 h1
          (by simpa using hbound n 0)
        simpa [coeffEnvelope] using h
      · have hj : j = 2 := by omega
        subst j
        have hu : A n 3 ≤ 3 := (hbound n 1).trans (by norm_num [Nat.factorial])
        have h := lc_low_bound (hn n) (hlc n) 2 h1 h2 hu
        simpa [coeffEnvelope] using h
      · have hj : j = 2*k+4 := by omega
        rw [hj]
        have hodd : A n (2*k+3) ≤ 3 / (Nat.factorial (3*(k+1)) : ℝ) := by
          simpa [Nat.mul_add] using hbound n (k+1)
        apply (hdec n k).trans (hodd.trans ?_)
        unfold coeffEnvelope
        exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (show (Nat.factorial (2*k+4-4) : ℝ) ≤ (Nat.factorial (3*(k+1)) : ℝ) by
            exact_mod_cast Nat.factorial_le (by omega : 2*k+4-4 ≤ 3*(k+1)))).trans
          (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    · rw [show j = 2*k+1 by omega]
      exact oddEnvelope n k
  let K : Set (ℕ → ℝ) := {a | ∀ j, a j ∈ Icc 0 (coeffEnvelope j)}
  have hK : IsCompact K := isCompact_pi_infinite fun j => isCompact_Icc
  obtain ⟨a, ha, subseq, hsubseq, hcl⟩ := hK.tendsto_subseq' (x := A)
    ((hev.mono (fun n hh => show A n ∈ K from fun j => ⟨hn n j, hh j⟩)).frequently)
  have hcoef (j : ℕ) : Tendsto (fun n => A (subseq n) j) atTop (𝓝 (a j)) :=
    tendsto_pi_nhds.mp hcl j
  refine ⟨a, subseq, hsubseq, (fun j => (ha j).1), (fun j => (ha j).2),
    hcoef, ?_, ?_, hev⟩
  · intro k
    exact tendsto_nhds_unique (hcoef _) ((hlim k).comp hsubseq.tendsto_atTop)
  · intro k
    exact le_of_tendsto_of_tendsto (hcoef _) (hcoef _) (Eventually.of_forall fun n => hdec (subseq n) k)

end Mo301860


open Filter Set Asymptotics
open scoped Topology

namespace Mo301860

def SeriesSummable (a : ℕ → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → Summable (fun j => |a j| * r ^ j)

noncomputable def reSeries (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' j, a j * x ^ j

noncomputable def cmSeries (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑' j, (a j : ℂ) * z ^ j

theorem SeriesSummable.real_apply {a : ℕ → ℝ} (h : SeriesSummable a) (x : ℝ) :
    Summable (fun j => a j * x ^ j) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow] using h |x| (abs_nonneg x)

theorem SeriesSummable.complex_apply_norm {a : ℕ → ℝ} (h : SeriesSummable a) (z : ℂ) :
    Summable (fun j => ‖(a j : ℂ) * z ^ j‖) := by
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] using h ‖z‖ (norm_nonneg z)

theorem SeriesSummable.complex_apply {a : ℕ → ℝ} (h : SeriesSummable a) (z : ℂ) :
    Summable (fun j => (a j : ℂ) * z ^ j) := (h.complex_apply_norm z).of_norm

theorem cmSeries_ofReal (a : ℕ → ℝ) (x : ℝ) : cmSeries a x = reSeries a x := by
  simp [cmSeries, reSeries, Complex.ofReal_tsum]

theorem norm_cmSeries_le {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (h : SeriesSummable a) (z : ℂ) :
    ‖cmSeries a z‖ ≤ reSeries a ‖z‖ := by
  unfold cmSeries reSeries
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha _)]
    using norm_tsum_le_tsum_norm (h.complex_apply_norm z)

theorem cmSeries_hasF {a : ℕ → ℝ} (h : SeriesSummable a) :
    HasFPowerSeriesOnBall (cmSeries a)
      (FormalMultilinearSeries.ofScalars ℂ (fun j => (a j : ℂ))) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun j => (a j : ℂ))
  have hp : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs]
      using h (r : ℝ) r.2
  have hps : p.sum = cmSeries a := by
    change FormalMultilinearSeries.ofScalarsSum (fun j => (a j : ℂ)) = _
    rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    rfl
  rw [← hps]
  exact hp ▸ p.hasFPowerSeriesOnBall (by simp [hp])

theorem cmSeries_differentiable {a : ℕ → ℝ} (h : SeriesSummable a) :
    Differentiable ℂ (cmSeries a) := by
  apply differentiableOn_univ.mp
  simpa using (cmSeries_hasF h).differentiableOn

theorem coeff_zero_of_cmSeries_zero {a : ℕ → ℝ} (h : SeriesSummable a)
    (hz : ∀ z, cmSeries a z = 0) : ∀ j, a j = 0 := by
  have he : cmSeries a = cmSeries (fun _ => 0) := by
    funext z
    rw [hz z]
    simp [cmSeries]
  have h1 := (cmSeries_hasF h).hasFPowerSeriesAt
  have h2 := (cmSeries_hasF (a := fun _ => 0) (by intro r hr; simp)).hasFPowerSeriesAt
  rw [he] at h1
  have h3 := h1.eq_formalMultilinearSeries h2
  intro j
  have hj := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff j) h3
  simpa [FormalMultilinearSeries.coeff_ofScalars] using hj

theorem SeriesSummable.shift {a : ℕ → ℝ} (h : SeriesSummable a) :
    SeriesSummable (fun j => a (j+1)) := by
  intro r hr
  rcases hr.eq_or_lt with hs | hs
  · subst r
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn' : n ≠ 0 := by simpa using hn
    simp [zero_pow hn']
  · have hh := ((summable_nat_add_iff 1).2 (h r hr)).div_const r
    apply hh.congr
    intro j
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hs.ne']

theorem cmSeries_succ {a : ℕ → ℝ} (h : SeriesSummable a) (z : ℂ) :
    cmSeries a z = (a 0 : ℂ) + z * cmSeries (fun j => a (j+1)) z := by
  have hs := (h.complex_apply z).sum_add_tsum_nat_add 1
  simpa only [cmSeries, Finset.sum_range_one, Nat.cast_zero, pow_zero, mul_one, pow_succ',
    ← mul_assoc, mul_comm _ z, ← tsum_mul_left] using hs.symm

theorem cmSeries_even {a : ℕ → ℝ} (h : ∀ k, a (2*k+1) = 0) (z : ℂ) :
    cmSeries a (-z) = cmSeries a z := by
  apply tsum_congr
  intro j
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show j = 2*k by omega, pow_mul, neg_sq, ← pow_mul]
  · rw [show j = 2*k+1 by omega, h k, Complex.ofReal_zero, zero_mul, zero_mul]

theorem odd_entire_strip {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hodd : ∀ z, g (-z) = -g z)
    (hreal : ∃ C : ℝ, ∀ x : ℝ, ‖g x‖ ≤ C)
    (hgrowth : ∃ A B : ℝ, ∀ w : ℂ,
      ‖g (Complex.exp w)‖ ≤ A * Real.exp (B * Real.exp ((2 / 3 : ℝ) * |w.re|))) :
    ∀ z, g z = 0 := by
  obtain ⟨C, hC⟩ := hreal
  obtain ⟨A, B, hAB⟩ := hgrowth
  have hStrip (w : ℂ) (hw0 : 0 ≤ w.im) (hw1 : w.im ≤ Real.pi) :
      ‖g (Complex.exp w)‖ ≤ C := by
    apply PhragmenLindelof.horizontal_strip (a := 0) (b := Real.pi)
      (f := fun w => g (Complex.exp w))
      (hg.comp Complex.differentiable_exp).diffContOnCl ?_ ?_ ?_ hw0 hw1
    · refine ⟨2 / 3, ?_, B, Asymptotics.IsBigO.of_bound A (Eventually.of_forall fun z => ?_)⟩
      · rw [sub_zero, div_self Real.pi_ne_zero]
        norm_num
      · simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hAB z
    · intro z hz
      have he : Complex.exp z = (Real.exp z.re : ℂ) := by
        rw [← Complex.re_add_im z, hz, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_exp]
        simp
      rw [he]
      exact hC _
    · intro z hz
      have he : Complex.exp z = (-Real.exp z.re : ℂ) := by
        conv_lhs => rw [← Complex.re_add_im z, hz]
        rw [Complex.exp_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi,
          Real.sin_pi]
        push_cast
        ring
      rw [he, ← Complex.ofReal_neg]
      exact hC _
  have hUpper (z : ℂ) (hz : 0 ≤ z.im) : ‖g z‖ ≤ C := by
    by_cases h0 : z = 0
    · simpa [h0] using hC 0
    rw [← Complex.exp_log h0]
    apply hStrip <;> simp only [Complex.log_im]
    · exact Complex.arg_nonneg_iff.mpr hz
    · exact Complex.arg_le_pi _
  have hAll (z : ℂ) : ‖g z‖ ≤ C := by
    by_cases hz : 0 ≤ z.im
    · exact hUpper z hz
    · simpa [hodd] using hUpper (-z) (by simp; linarith)
  have hb : Bornology.IsBounded (range g) :=
    (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : ℂ) C)).subset (range_subset_iff.mpr (by simpa using hAll))
  obtain ⟨c, hc⟩ := hg.exists_eq_const_of_bounded hb
  have hc0 : c = 0 := by
    have he := hodd 0
    rw [neg_zero, hc] at he
    change c = -c at he
    linear_combination he / 2
  intro z
  simp [hc, hc0]

end Mo301860

namespace Mo301860

theorem sum_by_threes (f : ℕ → ℝ) (hf : Summable f) :
    (∑' k : ℕ, (f (3*k) + f (3*k+1) + f (3*k+2))) = ∑' k, f k := by
  let G : ℕ → ℝ := fun k => ∑ i : Fin 3, f (k*3+i.val)
  have hs := (Nat.divModEquiv 3).symm.hasSum_iff.mpr hf.hasSum
  have hs' : HasSum G (∑' k, f k) :=
    hs.prod_fiberwise (fun k => hasSum_fintype (fun j : Fin 3 => f (k*3+j.val)))
  calc
    _ = ∑' k, G k := tsum_congr fun k => by
      simp [G, Fin.sum_univ_three, Nat.mul_comm 3]
    _ = _ := hs'.tsum_eq

noncomputable def expThird (x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ (3*k+2) / (Nat.factorial (3*k+2) : ℝ)

theorem expThird_comparison {x : ℝ} (hx : 1 ≤ x) :
    Real.exp x ≤ (7*x^2) * expThird x ∧ expThird x ≤ Real.exp x := by
  let f : ℕ → ℝ := fun j => x ^ j / (Nat.factorial j : ℝ)
  have hn (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have hs : Summable f := Real.summable_pow_div_factorial x
  have hs2 : Summable (fun k : ℕ => f (3*k+2)) := hs.comp_injective (fun _ _ h => by omega)
  have hs3 : Summable (fun k : ℕ => f (3*k+2+1)) := hs.comp_injective (fun _ _ h => by omega)
  have hs4 : Summable (fun k : ℕ => f (3*k+2+2)) := hs.comp_injective (fun _ _ h => by omega)
  have he : expThird x = ∑' k, f (3*k+2) := rfl
  have hsum : (∑' j, f j) = Real.exp x := (by rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq)
  have hs' : Summable (fun j => f (j+2)) := (summable_nat_add_iff 2).2 hs
  have hb := sum_by_threes (fun j => f (j+2)) hs'
  have hsplit : Real.exp x = 1+x+(∑' k : ℕ, (f (3*k+2)+f (3*k+2+1)+f (3*k+2+2))) := by
    rw [← hsum, ← hs.sum_add_tsum_nat_add 2, ← hb]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, f,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, pow_zero, pow_one, zero_add]
  have hf0 : f 2 = x^2/2 := by norm_num [f, Nat.factorial]
  have hfirst : x^2/2 ≤ expThird x := by
    rw [he, ← hf0]
    exact hs2.le_tsum 0 (fun k _ => hn _)
  have hinc (j i : ℕ) : f (j+i) ≤ x^i * f j := by
    dsimp [f]
    rw [pow_add]
    have hh₁ : (Nat.factorial j : ℝ) ≤ (Nat.factorial (j+i) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : j ≤ j+i)
    calc
      (x ^ j * x ^ i) / (Nat.factorial (j+i) : ℝ) ≤
        (x ^ j * x ^ i) / (Nat.factorial j : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hh₁
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hg := hs2.add hs3 |>.add hs4
    have hbound (k : ℕ) : f (3*k+2)+f (3*k+2+1)+f (3*k+2+2) ≤
        (1+x+x^2)*f (3*k+2) := by
      have h0 := hinc (3*k+2) 1
      have h1 := hinc (3*k+2) 2
      simp only [pow_one] at h0
      linarith
    have hh := hg.tsum_le_tsum hbound (hs2.mul_left (1+x+x^2))
    rw [tsum_mul_left, ← he] at hh
    rw [hsplit]
    have h0 : 1+x ≤ 4*expThird x := by nlinarith [sq_nonneg (x-1)]
    have h1 : 5+x+x^2 ≤ 7*x^2 := by nlinarith [sq_nonneg (x-1)]
    have hE0 : 0 ≤ expThird x := (by positivity : 0 ≤ x^2/2).trans hfirst
    have h2 := mul_le_mul_of_nonneg_right h1 hE0
    linarith
  · rw [he, ← hsum]
    apply tsum_comp_le_tsum_of_inj hs hn (i := fun k : ℕ => 3*k+2)
    intro j k h
    change 3*j+2 = 3*k+2 at h
    omega

theorem reSeries_bounds {a : ℕ → ℝ} (hs : SeriesSummable a) (ha : ∀ j, 0 ≤ a j)
    (ho : ∀ k, a (2*k+1) = 1 / (Nat.factorial (3*k+2) : ℝ))
    (he : ∀ k, a (2*k+4) ≤ a (2*k+3)) {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (t^2) / (7*t^5) ≤ reSeries a (t^3) ∧
      reSeries a (t^3) ≤ (a 0+a 2+2)*t^6*Real.exp (t^2) := by
  let x := t^3
  let f := fun j => a j * x^j
  have hx : 1 ≤ x := one_le_pow₀ ht
  have hn (j : ℕ) : 0 ≤ f j := mul_nonneg (ha j) (pow_nonneg (zero_le_one.trans hx) _)
  have hsf : Summable f := hs.real_apply x
  have hsev : Summable (fun k : ℕ => f (2*k)) := hsf.comp_injective (fun _ _ h => by omega)
  have hsod : Summable (fun k : ℕ => f (2*k+1)) := hsf.comp_injective (fun _ _ h => by omega)
  let H := ∑' k : ℕ, f (2*k+1)
  have hH : H = (1/t)*expThird (t^2) := by
    unfold H expThird
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp [f, x]
    rw [ho, ← pow_mul, ← pow_mul]
    have htp : t ≠ 0 := by positivity
    have e : 2*(3*k+2) = 3*(2*k+1)+1 := by omega
    rw [e, pow_succ]
    field_simp
  have hh : reSeries a x = (∑' k : ℕ, f (2*k)) + H := by
    exact (tsum_even_add_odd hsev hsod).symm
  have hHl : 0 ≤ H := tsum_nonneg (fun k => hn _)
  have hHbound := expThird_comparison (x := t^2) (one_le_pow₀ ht)
  have hHo : H ≤ Real.exp (t^2) := by
    rw [hH]
    have h := mul_le_mul_of_nonneg_left hHbound.2 (by positivity : 0 ≤ 1/t)
    exact h.trans (mul_le_of_le_one_left (Real.exp_pos _).le
      (by rw [div_le_iff₀ (by positivity : 0 < t)]; simpa using ht))
  refine ⟨?_, ?_⟩
  · apply le_trans _ (show H ≤ reSeries a x by
      rw [hh]
      exact le_add_of_nonneg_left (tsum_nonneg (fun k => hn (2*k))))
    rw [hH]
    have h := (div_le_iff₀ (by positivity : 0 < 7*t^5)).mpr
      (show Real.exp (t^2) ≤ ((1/t)*expThird (t^2))*(7*t^5) by
        calc
          _ ≤ (7*(t^2)^2)*expThird (t^2) := hHbound.1
          _ = _ := by field_simp)
    exact h
  · have hpre := hsev.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      mul_zero, mul_one, f, pow_zero] at hpre
    have hsev' := (summable_nat_add_iff 2).2 hsev
    have hsod' := (summable_nat_add_iff 1).2 hsod
    have tt (k : ℕ) : f (2*(k+2)) ≤ x * f (2*(k+1)+1) := by
      have e1 : 2*(k+2)=2*k+4 := by omega
      have e2 : 2*(k+1)+1=2*k+3 := by omega
      rw [e1,e2]
      dsimp [f]
      rw [show 2*k+4=(2*k+3)+1 by omega, pow_succ]
      have h := mul_le_mul_of_nonneg_right (he k) (show 0 ≤ x^(2*k+3)*x by positivity)
      linarith only [h]
    have ht' := hsev'.tsum_le_tsum tt (hsod'.mul_left x)
    rw [tsum_mul_left] at ht'
    have hh' : (∑' k : ℕ, f (2*(k+1)+1)) ≤ H := by
      have heq := hsod.sum_add_tsum_nat_add 1
      simpa only [Finset.sum_range_one, mul_zero, zero_add, H] using
        (show (∑' k : ℕ, f (2*(k+1)+1)) ≤ ∑' k : ℕ, f (2*k+1) by
          rw [← heq]
          exact le_add_of_nonneg_left (by simp [hn]))
    have hmain : reSeries a x ≤ a 0 + a 2 * x^2 + (1+x)*H := by
      rw [hh, ← hpre]
      have hm := mul_le_mul_of_nonneg_left hh' (show 0 ≤ x by positivity)
      dsimp [f] at ht'
      linarith
    apply hmain.trans
    have ht6 : 1 ≤ t^6 := one_le_pow₀ ht
    have hxp : 1+x ≤ 2*t^6 := by dsimp [x]; nlinarith [sq_nonneg (t^3-1)]
    have hep : 1 ≤ Real.exp (t^2) := Real.one_le_exp_iff.mpr (sq_nonneg t)
    have h1 : a 0 ≤ a 0*t^6*Real.exp (t^2) := by
      calc
        a 0 ≤ a 0*t^6 := by simpa using mul_le_mul_of_nonneg_left ht6 (ha 0)
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hep (mul_nonneg (ha 0) (by positivity))
    have h2 : a 2*x^2 ≤ a 2*t^6*Real.exp (t^2) := by
      rw [show x^2=t^6 by dsimp [x]; ring]
      simpa using mul_le_mul_of_nonneg_left hep (mul_nonneg (ha 2) (by positivity : 0 ≤ t^6))
    have h3 : (1+x)*H ≤ 2*t^6*Real.exp (t^2) := mul_le_mul hxp hHo hHl (by positivity)
    linarith

end Mo301860

namespace Mo301860

theorem eventually_gaussian_decay {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hbound : ∀ t : ℝ, 1 ≤ t →
      Real.exp (t^2) / (7*t^5) ≤ f (t^3) ∧ f (t^3) ≤ A*t^6*Real.exp (t^2))
    (he : EvalEstimate f) :
    ∀ᶠ t : ℝ in atTop, |f (-(t^3))| ≤ Real.exp (-(1/450 : ℝ)*t^2) := by
  let M : ℝ := 17 * Real.log A + 16 * Real.log 7
  have hlog : Tendsto (fun t : ℝ => Real.log t / t^2) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < (2:ℕ))).tendsto_div_nhds_zero
  have ht1 : Tendsto (fun t : ℝ => M/t^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have ht := ht1.add (hlog.const_mul 182)
  simp only [mul_zero, add_zero] at ht
  filter_upwards [eventually_ge_atTop (2:ℝ), ht.eventually
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1/450))] with t ht ht'
  have ht0 : 0 < t := by linarith
  have hsmall : M + 182*Real.log t ≤ (1/450 : ℝ)*t^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos ht0)).mp
    rw [add_div, mul_div_assoc]
    exact ht'
  have logb (u : ℝ) (hu : 1 ≤ u) :
      0 < f (u^3) ∧
      u^2 - Real.log 7 - 5*Real.log u ≤ Real.log (f (u^3)) ∧
      Real.log (f (u^3)) ≤ Real.log A + 6*Real.log u + u^2 := by
    have hup : 0 < u := by linarith
    obtain ⟨hl, hr⟩ := hbound u hu
    have hp : 0 < f (u^3) := (by positivity : 0 < Real.exp (u^2)/(7*u^5)).trans_le hl
    have hl' := Real.log_le_log (by positivity : 0 < Real.exp (u^2)/(7*u^5)) hl
    have hr' := Real.log_le_log hp hr
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul (by norm_num : (7:ℝ) ≠ 0) (pow_ne_zero _ hup.ne'), Real.log_pow] at hl'
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul hA.ne' (pow_ne_zero _ hup.ne'), Real.log_exp, Real.log_pow] at hr'
    norm_num at hl' hr'
    exact ⟨hp, by linarith only [hl'], hr'⟩
  obtain ⟨hp0, _, hu0⟩ := logb t (by linarith)
  obtain ⟨hp1, hl1, _⟩ := logb ((3/2:ℝ)*t) (by linarith)
  obtain ⟨hp2, hl2, _⟩ := logb ((2/3:ℝ)*t) (by linarith)
  obtain ⟨hp3, _, hu3⟩ := logb ((5/3:ℝ)*t) (by linarith)
  obtain ⟨hp4, _, hu4⟩ := logb ((3/5:ℝ)*t) (by linarith)
  by_cases h0 : f (-(t^3)) = 0
  · simp [h0, (Real.exp_pos _).le]
  have htab := he (t^3) (by positivity)
  have e1 : (27/8:ℝ)*t^3 = ((3/2:ℝ)*t)^3 := by ring
  have e2 : (8/27:ℝ)*t^3 = ((2/3:ℝ)*t)^3 := by ring
  have e3 : (125/27:ℝ)*t^3 = ((5/3:ℝ)*t)^3 := by ring
  have e4 : (27/125:ℝ)*t^3 = ((3/5:ℝ)*t)^3 := by ring
  rw [e1,e2,e3,e4] at htab
  have hl := Real.log_le_log (mul_pos (abs_pos.2 h0) (pow_pos (mul_pos hp1 hp2) _)) htab
  rw [Real.log_mul (abs_pos.2 h0).ne' (pow_pos (mul_pos hp1 hp2) _).ne',
    Real.log_mul (pow_pos hp0 _).ne' (pow_pos (mul_pos hp3 hp4) _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hp1.ne' hp2.ne', Real.log_mul hp3.ne' hp4.ne'] at hl
  rw [Real.log_mul (by norm_num : (3/2:ℝ) ≠ 0) ht0.ne'] at hl1
  rw [Real.log_mul (by norm_num : (2/3:ℝ) ≠ 0) ht0.ne'] at hl2
  rw [Real.log_mul (by norm_num : (5/3:ℝ) ≠ 0) ht0.ne'] at hu3
  rw [Real.log_mul (by norm_num : (3/5:ℝ) ≠ 0) ht0.ne'] at hu4
  have hcancel1 : Real.log (3/2:ℝ) + Real.log (2/3:ℝ) = 0 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hcancel2 : Real.log (5/3:ℝ) + Real.log (3/5:ℝ) = 0 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num at hl
  have hg : Real.log |f (-(t^3))| ≤ M + 182*Real.log t - (1/225:ℝ)*t^2 := by
    dsimp [M]
    rw [Real.log_abs]
    nlinarith only [hl, hu0, hl1, hl2, hu3, hu4, hcancel1, hcancel2]
  rw [← Real.exp_log (abs_pos.mpr h0)]
  apply Real.exp_le_exp.mpr
  linarith only [hg, hsmall]

theorem gaussian_decay {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ᶠ t : ℝ in atTop, |f (-(t^3))| ≤ Real.exp (-(1/450 : ℝ)*t^2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |f (-(t^3))| ≤ C * Real.exp (-(1/450 : ℝ)*t^2) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  let g := fun t : ℝ => f (-(t^3)) * Real.exp ((1/450 : ℝ)*t^2)
  have hg : Continuous g := by fun_prop
  obtain ⟨B, hB⟩ := (isBounded_iff_forall_norm_le.mp
    ((isCompact_Icc (a := (0:ℝ)) (b := T)).image hg).isBounded)
  let C := max 1 B
  refine ⟨C, zero_le_one.trans (le_max_left _ _), fun t ht => ?_⟩
  by_cases hTT : T ≤ t
  · exact (hT t hTT).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) B) (Real.exp_pos _).le)
  · have hb := hB (g t) ⟨t, ⟨ht, le_of_not_ge hTT⟩, rfl⟩
    rw [Real.norm_eq_abs, show g t = f (-(t^3)) * Real.exp ((1/450:ℝ)*t^2) by rfl,
      abs_mul, abs_of_pos (Real.exp_pos _)] at hb
    apply (le_div_iff₀ (Real.exp_pos _)).mpr at hb
    calc
      _ ≤ B / Real.exp ((1/450:ℝ)*t^2) := hb
      _ ≤ C / Real.exp ((1/450:ℝ)*t^2) := div_le_div_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]

end Mo301860

open MeasureTheory

namespace Mo301860

noncomputable def kernelCoeff (j : ℕ) : ℝ :=
  8 / ((3*(j:ℝ)+3)*(3*(j:ℝ)+5)*(3*(j:ℝ)+7))

theorem kernelCoeff_mem (j : ℕ) : 0 ≤ kernelCoeff j ∧ kernelCoeff j ≤ 1 := by
  have h0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  unfold kernelCoeff
  have h1 : 0 < (3*(j:ℝ)+3)*(3*(j:ℝ)+5)*(3*(j:ℝ)+7) := by positivity
  refine ⟨by positivity, (div_le_iff₀ h1).mpr ?_⟩
  have h2 : (3:ℝ)*5*7 ≤ (3*(j:ℝ)+3)*(3*(j:ℝ)+5)*(3*(j:ℝ)+7) := by gcongr <;> linarith
  linarith

theorem integral_kernelCoeff (j : ℕ) :
    (∫ u : ℝ in 0..1, u^(3*j+2)*(1-u^2)^2) = kernelCoeff j := by
  have e (u : ℝ) : u^(3*j+2)*(1-u^2)^2 =
      u^(3*j+2) - 2*u^(3*j+4) + u^(3*j+6) := by
    rw [show 3*j+4=(3*j+2)+2 by omega, show 3*j+6=(3*j+2)+4 by omega, pow_add, pow_add]
    ring
  simp_rw [e]
  have hi (k : ℕ) : IntervalIntegrable (fun u : ℝ => u^k) volume 0 1 :=
    (continuous_id.pow k).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hi _).sub ((hi _).const_mul 2)) (hi _),
    intervalIntegral.integral_sub (hi _) ((hi _).const_mul 2),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, kernelCoeff]
  have h0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have h₁ : (3*(j:ℝ)+3) ≠ 0 := by positivity
  have h₂ : (3*(j:ℝ)+5) ≠ 0 := by positivity
  have h₃ : (3*(j:ℝ)+7) ≠ 0 := by positivity
  simp only [show (2:ℝ)+1=3 by norm_num, show (4:ℝ)+1=5 by norm_num,
    show (6:ℝ)+1=7 by norm_num, add_assoc]
  field_simp [h₁,h₂,h₃]; ring

theorem kernel_summable {a : ℕ → ℝ} (hs : SeriesSummable a) :
    SeriesSummable (fun j => kernelCoeff j * a j) := by
  intro r hr
  apply (hs r hr).of_nonneg_of_le (fun j => by positivity)
  intro j
  rw [abs_mul, abs_of_nonneg (kernelCoeff_mem j).1]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (kernelCoeff_mem j).2)
    (pow_nonneg hr j)

theorem kernelSeries_eq_integral {a : ℕ → ℝ} (hs : SeriesSummable a) (x : ℝ) :
    reSeries (fun j => kernelCoeff j * a j) x =
      ∫ u : ℝ in 0..1, u^2*(1-u^2)^2 * reSeries a (u^3*x) := by
  let f := fun j (u : ℝ) => (a j * x^j) * (u^(3*j+2)*(1-u^2)^2)
  have hcont (j : ℕ) : Continuous (f j) := by dsimp [f]; fun_prop
  have hf (j : ℕ) : IntegrableOn (f j) (Ioc (0:ℝ) 1) :=
    ((hcont j).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hb (j : ℕ) : ∫ u in Ioc (0:ℝ) 1, ‖f j u‖ ≤ |a j| *|x| ^j := by
    have h := integral_mono_ae (hf j).norm
      (integrable_const (|a j| *|x| ^j) :
        Integrable (fun _ : ℝ => |a j| *|x| ^j) (volume.restrict (Ioc 0 1))) <|
      (ae_restrict_mem measurableSet_Ioc).mono fun u hu => by
        change u ∈ Ioc (0:ℝ) 1 at hu
        have h0 : 0 ≤ u := hu.1.le
        have h1 : 0 ≤ 1-u^2 := sub_nonneg.mpr (pow_le_one₀ h0 hu.2)
        have h2 : 1-u^2 ≤ 1 := by nlinarith
        have hh := mul_le_one₀ (pow_le_one₀ h0 hu.2 : u^(3*j+2) ≤ 1)
          (sq_nonneg (1-u^2)) (pow_le_one₀ h1 h2)
        simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0, abs_of_nonneg h1]
        exact mul_le_of_le_one_right (by positivity) hh
    simpa [Real.volume_Ioc] using h
  have hsum : Summable (fun j => ∫ u in Ioc (0:ℝ) 1, ‖f j u‖) :=
    (hs |x| (abs_nonneg x)).of_nonneg_of_le
      (fun j => integral_nonneg fun _ => norm_nonneg _) hb
  have htsum := integral_tsum_of_summable_integral_norm hf hsum
  have hip (u : ℝ) : (∑' j, f j u) = u^2*(1-u^2)^2 * reSeries a (u^3*x) := by
    rw [reSeries, ← tsum_mul_left]
    apply tsum_congr
    intro j
    simp only [f, mul_pow, ← pow_mul, pow_add]
    ring
  have hterm (j : ℕ) : (∫ u in Ioc (0:ℝ) 1, f j u) = kernelCoeff j * a j * x^j := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp [f]
    rw [intervalIntegral.integral_const_mul, integral_kernelCoeff]
    ring
  simpa only [hip, hterm, reSeries, intervalIntegral.integral_of_le zero_le_one] using htsum

noncomputable def residualCoeff (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 1 - 1/2
  | j+1 => a (j+2) - kernelCoeff j * a j

theorem residual_summable {a : ℕ → ℝ} (hs : SeriesSummable a) :
    SeriesSummable (residualCoeff a) := by
  intro t ht
  rw [← summable_nat_add_iff 1]
  have h := ((hs.shift.shift t ht).add (kernel_summable hs t ht)).mul_right t
  apply h.of_nonneg_of_le (fun _ => by positivity)
  intro j
  simp only [residualCoeff, pow_succ]
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg ht _)) ht

theorem residualCoeff_even {a : ℕ → ℝ}
    (ho : ∀ k, a (2*k+1) = 1 / (Nat.factorial (3*k+2) : ℝ)) (k : ℕ) :
    residualCoeff a (2*k) = 0 := by
  cases k with
  | zero =>
    have h0 := ho 0
    norm_num [Nat.factorial] at h0
    simp [residualCoeff, h0]
  | succ k =>
    rw [show 2*(k+1)=(2*k+1)+1 by omega, residualCoeff,
      show (2*k+1)+2=2*(k+1)+1 by omega, ho, ho]
    unfold kernelCoeff
    rw [show 3*(k+1)+2=(((3*k+2)+1)+1)+1 by omega]
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hf : (Nat.factorial (3*k+2) : ℝ) ≠ 0 := by positivity
    have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    field_simp; ring

theorem residual_odd {a : ℕ → ℝ}
    (ho : ∀ k, a (2*k+1) = 1 / (Nat.factorial (3*k+2) : ℝ)) (z : ℂ) :
    cmSeries (residualCoeff a) (-z) = -cmSeries (residualCoeff a) z := by
  rw [cmSeries, cmSeries, ← tsum_neg]
  apply tsum_congr
  intro j
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
  · simp [show j=2*k by omega, residualCoeff_even ho]
  · rw [show j=2*k+1 by omega, pow_add, pow_add, pow_one, pow_one, pow_mul, neg_sq, ← pow_mul]
    ring

theorem residual_identity {a : ℕ → ℝ} (hs : SeriesSummable a) (z : ℂ) :
    z * cmSeries (residualCoeff a) z =
      cmSeries a z - (a 0 : ℂ) - z/2 - z^2*cmSeries (fun j => kernelCoeff j*a j) z := by
  have he (j : ℕ) : residualCoeff a (j+1) = a (j+2) - kernelCoeff j*a j := rfl
  have ht : cmSeries (fun j => residualCoeff a (j+1)) z =
      cmSeries (fun j => a (j+2)) z - cmSeries (fun j => kernelCoeff j*a j) z := by
    simp only [cmSeries, he, Complex.ofReal_sub, sub_mul]
    exact ((hs.shift.shift.complex_apply z).tsum_sub ((kernel_summable hs).complex_apply z))
  calc
    _ = z*((residualCoeff a 0 : ℂ) + z*cmSeries (fun j => residualCoeff a (j+1)) z) :=
      congrArg (z * ·) (cmSeries_succ (residual_summable hs) z)
    _ = _ := by
      rw [ht, cmSeries_succ hs z, cmSeries_succ hs.shift z]
      simp only [residualCoeff, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring

end Mo301860

open MeasureTheory Polynomial

namespace Mo301860

theorem integrable_gaussian_moment {g : ℝ → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ t : ℝ, 0 ≤ t → |g t| ≤ C * Real.exp (-(1/450:ℝ)*t^2)) (k : ℕ) :
    IntegrableOn (fun t => t^k * g t) (Ioi (0:ℝ)) := by
  have hh := integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/450)
    (show -1 < (k:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])
  simp only [Real.rpow_natCast] at hh
  refine (hh.const_mul C).mono' ?_ ?_
  · exact ((continuous_id.pow k).mul hg).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.le _)]
    have h := mul_le_mul_of_nonneg_left (hC t ht.le) (pow_nonneg ht.le k)
    exact h.trans_eq (by ring)

theorem kernel_change_vars (g : ℝ → ℝ) (t : ℝ) :
    t^7 * (∫ u : ℝ in 0..1, u^2*(1-u^2)^2*g (u*t)) =
      ∫ u : ℝ in 0..t, u^2*(t^2-u^2)^2*g u := by
  have h := intervalIntegral.mul_integral_comp_mul_right
    (a := (0:ℝ)) (b := 1) (c := t) (f := fun u : ℝ => u^2*(t^2-u^2)^2*g u)
  rw [zero_mul, one_mul] at h
  convert h using 1
  have e (u : ℝ) : (u*t)^2*(t^2-(u*t)^2)^2*g (u*t) =
      t^6*(u^2*(1-u^2)^2*g (u*t)) := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem moment_set_bound {g : ℝ → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ t : ℝ, 0 ≤ t → |g t| ≤ C * Real.exp (-(1/450:ℝ)*t^2))
    (k : ℕ) :
    IntegrableOn (fun t => t^k * |g t|) (Ioi (0:ℝ)) :=
  integrable_gaussian_moment hg.abs (by simpa only [abs_abs] using hC) k

theorem kernel_interval_bound {g : ℝ → ℝ} (hg : Continuous g)
    (h2 : IntegrableOn (fun t => t^2*|g t|) (Ioi (0:ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    |∫ u : ℝ in 0..t, u^2*(t^2-u^2)^2*g u| ≤
      t^4 * (∫ u in Ioi (0:ℝ), u^2*|g u|) := by
  let f := fun u : ℝ => u^2*(t^2-u^2)^2*g u
  let F := fun u : ℝ => u^2*|g u|
  have hfcont : Continuous f := by dsimp [f]; fun_prop
  have hfint : IntegrableOn f (Ioc 0 t) :=
    (hfcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le ht]
  apply (norm_integral_le_integral_norm f).trans
  have hlocal : (∫ u in Ioc (0:ℝ) t, ‖f u‖) ≤ ∫ u in Ioc (0:ℝ) t, t^4*F u := by
    refine integral_mono_ae hfint.norm ((h2.mono_set Ioc_subset_Ioi_self).const_mul (t^4))
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_)
    change u ∈ Ioc (0:ℝ) t at hu
    have hsq : u^2 ≤ t^2 := pow_le_pow_left₀ hu.1.le hu.2 _
    have hq : (t^2-u^2)^2 ≤ t^4 := by
      have h := pow_le_pow_left₀ (sub_nonneg.mpr hsq)
        (show t^2-u^2 ≤ t^2 by nlinarith) 2
      simpa only [← pow_mul] using h
    simp only [f, F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_nonneg (sq_nonneg (t^2-u^2))]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (sq_nonneg u)) (abs_nonneg (g u))
    exact h.trans_eq (by ring)
  apply hlocal.trans
  rw [integral_const_mul]
  have hh : (∫ u in Ioc (0:ℝ) t, F u) ≤ ∫ u in Ioi (0:ℝ), F u :=
    setIntegral_mono_set h2
      (Eventually.of_forall fun _ => by dsimp [F]; positivity)
      (Eventually.of_forall fun _ hu => hu.1)
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem bounded_poly_coeff_one_zero {p : Polynomial ℝ} {B : ℝ}
    (hb : ∀ t : ℝ, 1 ≤ t → |p.eval t| ≤ B) : p.coeff 1 = 0 := by
  by_contra! h1
  have hd := le_natDegree_of_ne_zero h1
  have hpos : 0 < p.degree := by
    rw [degree_eq_natDegree (by intro he; simp [he] at h1)]
    exact_mod_cast (show 0 < p.natDegree by omega)
  have ht := p.abs_tendsto_atTop hpos
  have hbad := (eventually_ge_atTop (1:ℝ)).and (ht.eventually (eventually_gt_atTop B))
  obtain ⟨t, hT, hbT⟩ := hbad.exists
  exact hbT.not_ge (hb t hT)

theorem constant_term_vanishes {g : ℝ → ℝ} (hg : Continuous g)
    {C a0 : ℝ}
    (hC : ∀ t : ℝ, 0 ≤ t → |g t| ≤ C * Real.exp (-(1/450:ℝ)*t^2))
    (heq : ∀ t : ℝ, 1 ≤ t → t*g t =
      a0*t - t^4/2 + ∫ u : ℝ in 0..t, u^2*(t^2-u^2)^2*g u) :
    a0 = 0 := by
  let I := fun k : ℕ => ∫ u in Ioi (0:ℝ), u^k*g u
  let J := fun k : ℕ => ∫ u in Ioi (0:ℝ), u^k*|g u|
  let p : Polynomial ℝ := Polynomial.C (I 2-1/2)*X^4 +
    Polynomial.C (-2*I 4)*X^2 + Polynomial.C a0*X
  have hp (t : ℝ) : p.eval t = (I 2-1/2)*t^4-2*(I 4)*t^2+a0*t := by
    simp only [p, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  have hm (k : ℕ) := integrable_gaussian_moment hg hC k
  have hma (k : ℕ) := moment_set_bound hg hC k
  have htc : ∃ D : ℝ, ∀ t : ℝ, 1 ≤ t → |t*g t| ≤ D := by
    have hdecay : Tendsto (fun t : ℝ => |t| ^ (1:ℝ)*Real.exp (-(1/450:ℝ)*t^2))
        atTop (𝓝 0) :=
      (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
        (by norm_num : (0:ℝ) < 1/450) 1).mono_left atTop_le_cocompact
    have hdecay' := hdecay.const_mul C
    simp only [Real.rpow_one,mul_zero] at hdecay'
    obtain ⟨T,hT⟩ := eventually_atTop.mp (hdecay'.eventually
      (eventually_le_nhds (by norm_num : (0:ℝ)<1)))
    have hg' : Continuous (fun t : ℝ => t*g t) := continuous_id.mul hg
    obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp
      ((isCompact_Icc (a := (1:ℝ)) (b := T)).image hg').isBounded
    refine ⟨max 1 B, fun t ht => ?_⟩
    by_cases h : T ≤ t
    · have hh := mul_le_mul_of_nonneg_left (hC t (by linarith)) (abs_nonneg t)
      rw [abs_mul]
      exact (hh.trans_eq (by ring)).trans ((hT t h).trans (le_max_left _ _))
    · have hh := hB (t*g t) ⟨t, ⟨ht, le_of_not_ge h⟩,rfl⟩
      exact hh.trans (le_max_right _ _)
  obtain ⟨D,hD⟩ := htc
  have hpB (t : ℝ) (ht : 1 ≤ t) : |p.eval t| ≤ D + 4*J 6 := by
    have ht0 : 0 ≤ t := by linarith
    let R := fun k : ℕ => ∫ u in Ioi t, u^k*g u
    have hpart (k : ℕ) : (∫ u : ℝ in 0..t, u^k*g u) = I k - R k := by
      exact (intervalIntegral.integral_Ioi_sub_Ioi (hm k) ht0).symm
    have hpart6 : |∫ u : ℝ in 0..t, u^6*g u| ≤ J 6 := by
      rw [intervalIntegral.integral_of_le ht0, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm (fun u : ℝ => u^6*g u)).trans
        (by have he (u : ℝ) : ‖u^6 * g u‖ = u^6 * |g u| := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u^6)]
            simp_rw [he]
            exact setIntegral_mono_set (hma 6) (Eventually.of_forall fun u => by positivity)
              (Eventually.of_forall fun u hu => hu.1))
    have htail (k l : ℕ) (hkl : k+l=6) : |t^l * R k| ≤ J 6 := by
      have hint := (hma 6).mono_set (Ioi_subset_Ioi ht0)
      dsimp only [R]
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      apply (norm_integral_le_integral_norm (fun u : ℝ => t^l*(u^k*g u))).trans
      have hpoint : ∀ᵐ u : ℝ ∂(volume.restrict (Ioi t)),
          ‖t^l*(u^k*g u)‖ ≤ u^6*|g u| := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        change t < u at hu
        have hu0 := ht0.trans hu.le
        have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 hu.le l)
          (mul_nonneg (pow_nonneg hu0 k) (abs_nonneg (g u)))
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 l),
          abs_of_nonneg (pow_nonneg hu0 k)]
        calc
          _ ≤ u^l*(u^k*|g u|) := h
          _ = _ := by rw [← mul_assoc, ← pow_add, show l+k=6 by omega]
      exact (integral_mono_ae (((hm k).mono_set (Ioi_subset_Ioi ht0)).const_mul (t^l)).norm
        hint hpoint).trans
        (setIntegral_mono_set (hma 6) (Eventually.of_forall fun _ => by positivity)
          (Eventually.of_forall fun u hu => ht0.trans_lt hu))
    have hkernel (u : ℝ) : u^2*(t^2-u^2)^2*g u =
        t^4*(u^2*g u) - 2*t^2*(u^4*g u) + u^6*g u := by ring
    have hi (k : ℕ) : IntervalIntegrable (fun u : ℝ => u^k*g u) volume 0 t :=
      ((continuous_id.pow k).mul hg).intervalIntegrable _ _
    have h := heq t ht
    simp_rw [hkernel] at h
    rw [intervalIntegral.integral_add (((hi 2).const_mul _).sub ((hi 4).const_mul _)) (hi 6),
      intervalIntegral.integral_sub ((hi 2).const_mul _) ((hi 4).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hpart 2, hpart 4] at h
    have hcalc : p.eval t =
        t*g t + t^4 * R 2 - 2*(t^2 * R 4) - (∫ u : ℝ in 0..t, u^6*g u) := by
      rw [hp]
      linear_combination -h
    rw [hcalc]
    have hB := abs_add_le (t*g t) (t^4*R 2)
    have hB' := abs_sub (t*g t+t^4*R 2) (2*(t^2*R 4))
    have hB'' := abs_sub (t*g t+t^4*R 2-2*(t^2*R 4)) (∫ u : ℝ in 0..t,u^6*g u)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hB'
    linarith only [hB,hB',hB'',hD t ht,htail 2 4 rfl,htail 4 2 rfl,hpart6]
  have hc := bounded_poly_coeff_one_zero hpB
  simpa only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, if_neg (by decide : 1 ≠ 4),
    if_neg (by decide : 1 ≠ 2), if_true, mul_zero, zero_add, mul_one] using hc

end Mo301860

namespace Mo301860

noncomputable def scaledCoeff (m : ℕ) (p : Polynomial ℝ) (j : ℕ) : ℝ :=
  p.coeff j / (Real.sqrt m * ((m : ℝ)*Real.sqrt m)^j)

noncomputable def scaledEval (m : ℕ) (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt m)⁻¹ * p.eval (((m : ℝ)*Real.sqrt m)⁻¹*x)

theorem scaled_summable (m : ℕ) (p : Polynomial ℝ) : SeriesSummable (scaledCoeff m p) := by
  intro r hr
  apply summable_of_ne_finset_zero (s := Finset.range (p.natDegree+1))
  intro j hj
  simp only [Finset.mem_range, not_lt] at hj
  simp [scaledCoeff, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]

theorem scaledEval_series (m : ℕ) (p : Polynomial ℝ) (x : ℝ) :
    scaledEval m p x = reSeries (scaledCoeff m p) x := by
  unfold scaledEval reSeries
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, tsum_eq_sum (s := Finset.range (p.natDegree+1))]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [scaledCoeff, mul_pow, inv_pow]
    ring
  · intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [scaledCoeff, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]

theorem scaled_lc (m : ℕ) (p : Polynomial ℝ)
    (h : ∀ j, p.coeff j * p.coeff (j+2) ≤ (p.coeff (j+1))^2) (j : ℕ) :
    scaledCoeff m p j * scaledCoeff m p (j+2) ≤ (scaledCoeff m p (j+1))^2 := by
  unfold scaledCoeff
  rw [div_mul_div_comm, div_pow]
  rw [show Real.sqrt m * ((m:ℝ)*Real.sqrt m)^j *
      (Real.sqrt m * ((m:ℝ)*Real.sqrt m)^(j+2)) =
      (Real.sqrt m * ((m:ℝ)*Real.sqrt m)^(j+1))^2 by simp only [pow_add]; ring]
  exact div_le_div_of_nonneg_right (h j) (sq_nonneg _)

theorem scaled_odd (m : ℕ) (p : Polynomial ℝ) (k : ℕ) :
    scaledCoeff m p (2*k+1) = p.coeff (2*k+1) / (m : ℝ)^(3*k+2) := by
  have hh : ((m : ℝ)*Real.sqrt m)^2 = (m : ℝ)^3 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have h0 : Real.sqrt m * (((m:ℝ)*Real.sqrt m)^(2*k+1)) = (m:ℝ)^(3*k+2) := by
    rw [pow_succ, pow_mul, hh, ← pow_mul, pow_add]
    calc
      _ = (m : ℝ)^(3*k) * ((m:ℝ)*(Real.sqrt m)^2) := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  simp only [scaledCoeff, h0]

theorem exists_limit_of_target (h : type_of% @OMA.S_mo_301860.main) :
    ∃ a : ℕ → ℝ,
      SeriesSummable a ∧ (∀ j, 0 ≤ a j) ∧
      (∀ k, a (2*k+1) = 1 / (Nat.factorial (3*k+2) : ℝ)) ∧
      (∀ k, a (2*k+4) ≤ a (2*k+3)) ∧ EvalEstimate (reSeries a) := by
  classical
  have hw (n : ℕ) := h (n+1) (by omega)
  choose P hpdeg hppos hpb hpsplit using hw
  let S := fun n => (X+1) * P n
  let m := fun n : ℕ => 3*n+2
  let A := fun n => scaledCoeff (m n) (S n)
  have hm (n : ℕ) : 1 ≤ m n := by dsimp [m]; omega
  have hp0 (n : ℕ) : P n ≠ 0 := by
    intro hh
    have h0 := hppos n 0 (by omega)
    simp [hh] at h0
  have hsdeg (n : ℕ) : (S n).natDegree = 2*(n+1) := by
    unfold S
    rw [natDegree_mul (by exact (show (X + 1 : Polynomial ℝ).Monic by simpa using monic_X_add_C (1:ℝ)).ne_zero) (hp0 n),
      hpdeg n]
    rw [show (X+1 : Polynomial ℝ).natDegree = 1 by simpa using natDegree_X_add_C (1:ℝ)]
    omega
  have hszero (n j : ℕ) (hj : 2*(n+1) < j) : (S n).coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt ((hsdeg n).symm ▸ hj)
  have hspos (n j : ℕ) (hj : j ≤ 2*(n+1)) : 0 < (S n).coeff j := by
    rcases j with (_ | j)
    · simp [S, add_mul, coeff_add]
      exact hppos n 0 (by omega)
    · change 0 < ((X+1)*P n).coeff (j+1)
      rw [coeff_X_add_one_mul]
      have hj' : j < 2*(n+1) := by omega
      apply add_pos_of_pos_of_nonneg (hppos n j hj')
      by_cases hh : j+1 < 2*(n+1)
      · exact (hppos n _ hh).le
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [hpdeg n]; omega)]
  have hsn (n j : ℕ) : 0 ≤ (S n).coeff j := by
    by_cases hj : j ≤ 2*(n+1)
    · exact (hspos n j hj).le
    · rw [hszero n j (by omega)]
  have hss (n : ℕ) : (S n).Splits :=
    (show (X+1 : Polynomial ℝ).Splits from by simpa using Splits.X_add_C (1:ℝ)).mul (hpsplit n)
  have hsodd (n k : ℕ) : (S n).coeff (2*k+1) = block (m n) k := by
    by_cases hk : k < n+1
    · change ((X+1)*P n).coeff (2*k+1) = _
      rw [coeff_X_add_one_mul, hpb n k hk]
      simp only [block, m, show 3*(n+1)-1=3*n+2 by omega]
    · rw [hszero n _ (by omega)]
      unfold block
      have hh : m n < 3*k := by dsimp [m]; omega
      rw [Nat.choose_eq_zero_of_lt hh, Nat.choose_eq_zero_of_lt (by omega : m n < 3*k+1),
        Nat.choose_eq_zero_of_lt (by omega : m n < 3*k+2)]
      simp
  have hnon (n j : ℕ) : 0 ≤ A n j := by
    change 0 ≤ scaledCoeff _ _ _
    unfold scaledCoeff
    exact div_nonneg (hsn n j) (by positivity)
  have hprefix (n i j : ℕ) (hij : i ≤ j) (hj : 0 < A n j) : 0 < A n i := by
    have hnd : j ≤ 2*(n+1) := by
      by_contra! he
      have hh : A n j = 0 := by simp [A, scaledCoeff, hszero n j he]
      rw [hh] at hj
      exact (lt_irrefl _ hj)
    have hm0 : (0:ℝ) < (m n : ℝ) := by exact_mod_cast (show 0 < m n by linarith [hm n])
    exact div_pos (hspos n i (hij.trans hnd)) (by positivity)
  have hlc (n j : ℕ) : A n j * A n (j+2) ≤ (A n (j+1))^2 :=
    scaled_lc (m n) (S n) (split_logConcave (hss n) (hsn n) (hspos n 0 (by omega))) j
  have haodd (n k : ℕ) : A n (2*k+1) = block (m n) k / (m n : ℝ)^(3*k+2) := by
    change scaledCoeff _ _ (2*k+1) = _
    rw [scaled_odd, hsodd]
  have hstep (n k : ℕ) : A n (2*(k+1)+1) ≤ A n (2*k+1) := by
    rw [haodd, haodd]
    have hm0 : (0:ℝ) < (m n : ℝ) := by exact_mod_cast (show 0 < m n by linarith [hm n])
    rw [show 3*(k+1)+2=(3*k+2)+3 by omega, pow_add]
    calc
      _ ≤ (m n : ℝ)^3 * block (m n) k / ((m n : ℝ)^(3*k+2)*(m n : ℝ)^3) :=
        div_le_div_of_nonneg_right (block_step _ _) (by positivity)
      _ = _ := by rw [mul_comm ((m n : ℝ)^3), mul_div_mul_right _ _ (pow_ne_zero _ hm0.ne')]
  have hbound (n k : ℕ) : A n (2*k+1) ≤ 3 / (Nat.factorial (3*k) : ℝ) := by
    rw [haodd]
    exact block_div_bound _ _ (hm n)
  have hm_tendsto : Tendsto m atTop atTop := by
    exact tendsto_atTop_mono (fun n => show n ≤ m n by dsimp [m]; omega) tendsto_id
  have ht (k : ℕ) : Tendsto (fun n => A n (2*k+1)) atTop
      (𝓝 (1 / (Nat.factorial (3*k+2) : ℝ))) := by
    simp_rw [haodd]
    exact (block_div_tendsto k).comp hm_tendsto
  obtain ⟨a, subseq, hsubseq, ha, henv, hcoef, hao, hae, hAenv⟩ :=
    compact_coefficients hnon hprefix hlc hstep hbound ht
  have haS : SeriesSummable a := by
    intro r hr
    refine (summable_envelope r).of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    rw [abs_of_nonneg (ha j)]
    exact mul_le_mul_of_nonneg_right (henv j) (pow_nonneg hr j)
  have hf (x : ℝ) : Tendsto (fun n => scaledEval (m (subseq n)) (S (subseq n)) x) atTop
      (𝓝 (reSeries a x)) := by
    simp_rw [scaledEval_series]
    apply tendsto_tsum_of_dominated_convergence (summable_envelope |x|)
      (fun j => (hcoef j).mul_const (x^j))
    filter_upwards [hsubseq.tendsto_atTop.eventually hAenv] with n hh j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnon (subseq n) j), abs_pow]
    exact mul_le_mul_of_nonneg_right (hh j) (pow_nonneg (abs_nonneg _) _)
  have hPn (n : ℕ) : EvalEstimate (scaledEval (m n) (S n)) := by
    exact EvalEstimate.scale
      (split_eval_estimate (hss n) (hsn n) (hspos n 0 (by omega)))
      (by positivity) (by positivity)
      (fun _ hx => (nonnegative_coeff_eval_pos (hsn n) (hspos n 0 (by omega)) hx).le)
  refine ⟨a, haS, ha, hao, hae, ?_⟩
  intro r hr
  have hL := (hf (-r)).abs.mul (((hf ((27/8:ℝ)*r)).mul (hf ((8/27:ℝ)*r))).pow 8)
  have hR := ((hf r).pow 9).mul (((hf ((125/27:ℝ)*r)).mul (hf ((27/125:ℝ)*r))).pow 4)
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n => hPn (subseq n) r hr)

end Mo301860

namespace Mo301860

theorem continuous_reSeries {a : ℕ → ℝ} (hs : SeriesSummable a) :
    Continuous (reSeries a) := by
  have h := Complex.continuous_re.comp ((cmSeries_differentiable hs).continuous.comp Complex.continuous_ofReal)
  simpa [Function.comp_def, cmSeries_ofReal] using h

theorem real_residual_identity {a : ℕ → ℝ} (hs : SeriesSummable a) (x : ℝ) :
    x * reSeries (residualCoeff a) x =
      reSeries a x - a 0 - x/2 - x^2*reSeries (fun j => kernelCoeff j*a j) x := by
  have h := residual_identity hs (x : ℂ)
  rw [cmSeries_ofReal, cmSeries_ofReal, cmSeries_ofReal] at h
  exact_mod_cast h

theorem exists_cube_root_ge_one {x : ℝ} (hx : 1 ≤ x) :
    ∃ t : ℝ, 1 ≤ t ∧ t^3 = x := by
  refine ⟨x ^ (1/3:ℝ), Real.one_le_rpow hx (by norm_num), ?_⟩
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx)]
  norm_num

theorem strip_growth_of_cubic_bound {q : ℂ → ℂ} (hq : Continuous q)
    {A : ℝ}
    (hB : ∀ (t : ℝ), 1 ≤ t → ∀ z : ℂ, ‖z‖ = t^3 →
      ‖q z‖ ≤ A*t^12*Real.exp (t^2)) :
    ∃ B D : ℝ, ∀ w : ℂ,
      ‖q (Complex.exp w)‖ ≤ B*Real.exp (D*Real.exp ((2/3:ℝ)*|w.re|)) := by
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_closedBall (0:ℂ) 1).image hq).isBounded
  refine ⟨max 0 (max A K), 13, fun w => ?_⟩
  by_cases hw : 0 ≤ w.re
  · let t := Real.exp (w.re/3)
    have ht : 1 ≤ t := Real.one_le_exp_iff.mpr (by linarith)
    have hh (j : ℕ) : t^j = Real.exp ((j:ℝ)*(w.re/3)) := by
      dsimp [t]
      rw [Real.exp_nat_mul]
    have ht3 : ‖Complex.exp w‖ = t^3 := by
      rw [Complex.norm_exp, hh]
      congr 1
      push_cast
      ring
    refine (hB t ht _ ht3).trans ?_
    rw [mul_assoc, hh, hh, ← Real.exp_add, abs_of_nonneg hw]
    apply mul_le_mul (le_max_left A K |>.trans (le_max_right _ _)) _ (Real.exp_pos _).le
      (le_max_left _ _)
    apply Real.exp_le_exp.mpr
    have h0 := Real.add_one_le_exp ((2/3:ℝ)*w.re)
    norm_num
    rw [show 2*(w.re/3)=(2/3:ℝ)*w.re by ring]
    linarith only [h0, hw]
  · have hz : Complex.exp w ∈ Metric.closedBall (0:ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr (le_of_not_ge hw)
    have hk := hK _ ⟨Complex.exp w, hz, rfl⟩
    have hC : (0:ℝ) ≤ max 0 (max A K) := le_max_left _ _
    calc
      _ ≤ K := hk
      _ ≤ max 0 (max A K) := (le_max_right A K).trans (le_max_right _ _)
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (by positivity)) hC

theorem no_series_limit {a : ℕ → ℝ} (hs : SeriesSummable a) (ha : ∀ j, 0 ≤ a j)
    (ho : ∀ k, a (2*k+1) = 1 / (Nat.factorial (3*k+2) : ℝ))
    (he : ∀ k, a (2*k+4) ≤ a (2*k+3))
    (hEval : EvalEstimate (reSeries a)) : False := by
  let A : ℝ := a 0 + a 2 + 2
  have hA : 0 < A := by dsimp [A]; linarith [ha 0,ha 2]
  have hf := continuous_reSeries hs
  have hB (t : ℝ) (ht : 1 ≤ t) := reSeries_bounds hs ha ho he ht
  obtain ⟨C, hC0, hC⟩ := gaussian_decay hf (eventually_gaussian_decay hA hB hEval)
  let f := reSeries a
  let g := fun t : ℝ => f (-(t^3))
  have hg : Continuous g := by dsimp [g,f]; fun_prop
  let b := fun j => kernelCoeff j * a j
  let q := cmSeries (residualCoeff a)
  have hq := cmSeries_differentiable (residual_summable hs)
  have hqneg (z : ℂ) : q (-z) = -q z := residual_odd ho z
  have hba (j : ℕ) : 0 ≤ b j := mul_nonneg (kernelCoeff_mem j).1 (ha j)
  have hk (j : ℕ) : b j ≤ a j :=
    mul_le_of_le_one_left (ha j) (kernelCoeff_mem j).2
  have hbs : SeriesSummable b := kernel_summable hs
  have hb_le {r : ℝ} (hr : 0 ≤ r) : reSeries b r ≤ f r := by
    exact (hbs.real_apply r).tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_right (hk j) (pow_nonneg hr _)) (hs.real_apply r)
  have hRest (z : ℂ) :
      ‖z‖*‖q z‖ ≤ ‖cmSeries a z‖ + a 0 + ‖z‖/2 + ‖z‖^2*‖cmSeries b z‖ := by
    rw [← norm_mul, show q = cmSeries (residualCoeff a) by rfl, residual_identity hs]
    have h1 := norm_sub_le (cmSeries a z) (a 0 : ℂ)
    have h2 := norm_sub_le (cmSeries a z-(a 0:ℂ)) (z/2)
    have h3 := norm_sub_le (cmSeries a z-(a 0:ℂ)-z/2) (z^2*cmSeries b z)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha 0), norm_div, norm_mul,
      norm_pow, Complex.norm_ofNat] at h1 h2 h3
    linarith only [h1,h2,h3]
  have hQbound (t : ℝ) (ht : 1 ≤ t) (z : ℂ) (hz : ‖z‖ = t^3) :
      ‖q z‖ ≤ (2*A+a 0+1)*t^12*Real.exp (t^2) := by
    have h0 : 1 ≤ ‖z‖ := hz ▸ one_le_pow₀ ht
    have hF : ‖cmSeries a z‖ ≤ A*t^6*Real.exp (t^2) :=
      (norm_cmSeries_le ha hs z).trans (hz.symm ▸ (hB t ht).2)
    have hFb : ‖cmSeries b z‖ ≤ A*t^6*Real.exp (t^2) :=
      (norm_cmSeries_le hba hbs z).trans ((hb_le (norm_nonneg _)).trans (hz.symm ▸ (hB t ht).2))
    have h1 : ‖q z‖ ≤ ‖z‖*‖q z‖ := by
      simpa using mul_le_mul_of_nonneg_right h0 (norm_nonneg (q z))
    have h2 : ‖z‖^2*‖cmSeries b z‖ ≤ A*t^12*Real.exp (t^2) := by
      rw [hz]
      exact (mul_le_mul_of_nonneg_left hFb (sq_nonneg _)).trans_eq (by ring)
    have h3 : ‖cmSeries a z‖ ≤ A*t^12*Real.exp (t^2) := by
      apply hF.trans
      gcongr
      decide
    have hp : 1 ≤ t^12*Real.exp (t^2) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (Real.one_le_exp_iff.mpr (sq_nonneg t))
    have h4 : a 0 ≤ a 0*(t^12*Real.exp (t^2)) := by
      simpa using mul_le_mul_of_nonneg_left hp (ha 0)
    have h5 : ‖z‖/2 ≤ t^12*Real.exp (t^2) := by
      rw [hz]
      have h6 : t^3 ≤ t^12 := pow_le_pow_right₀ ht (by decide)
      have h7 : t^12 ≤ t^12*Real.exp (t^2) := by
        simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (sq_nonneg t))
          (show 0 ≤ t^12 by positivity)
      linarith only [h6,h7,show 0 ≤ t^3 by positivity]
    linarith only [hRest z,h1,h2,h3,h4,h5]
  have hGrowth := strip_growth_of_cubic_bound hq.continuous
    hQbound
  have hD (t : ℝ) :
      t^7 * reSeries b (-(t^3)) = ∫ u : ℝ in 0..t, u^2*(t^2-u^2)^2*g u := by
    rw [kernelSeries_eq_integral hs]
    have h := kernel_change_vars g t
    convert h using 2
    have harg (u : ℝ) : u^3 * -(t^3) = -((u*t)^3) := by ring
    simp only [harg, g, f]
  have h2int := moment_set_bound hg hC 2
  let J : ℝ := ∫ u in Ioi (0:ℝ), u^2*|g u|
  have hJ : 0 ≤ J := integral_nonneg (fun _ => by positivity)
  have hQneg (t : ℝ) (ht : 1 ≤ t) :
      ‖q (-(t^3):ℝ)‖ ≤ C+a 0+1+J := by
    have ht0 : 0 ≤ t := by linarith
    have h1 : 1 ≤ t^3 := one_le_pow₀ ht
    have hin := kernel_interval_bound hg h2int ht0
    have hb : t^3 * |reSeries b (-(t^3))| ≤ J := by
      rw [← hD t, abs_mul, abs_of_nonneg (show 0 ≤ t^7 by positivity)] at hin
      apply (mul_le_mul_iff_of_pos_left (show 0 < t^4 by positivity)).mp
      exact (show t^4*(t^3*|reSeries b (-(t^3))|) ≤ t^4*J by
        calc
          _ = t^7*|reSeries b (-(t^3))| := by ring
          _ ≤ _ := hin)
    have hFt : |g t| ≤ C := (hC t ht0).trans
      (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.mpr (by nlinarith)))
    have h := hRest (Complex.ofReal (-(t^3)))
    simp only [cmSeries_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (show 0 ≤ t^3 by positivity)] at h
    have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ t^3 by positivity)
    change |reSeries a (-(t^3))| ≤ C at hFt
    have hc1 : C+a 0 ≤ (C+a 0)*t^3 := by
      simpa using mul_le_mul_of_nonneg_left h1 (add_nonneg hC0 (ha 0))
    rw [show ‖q (-(t^3):ℝ)‖ = ‖q (Complex.ofReal (-(t^3)))‖ by rfl]
    apply (mul_le_mul_iff_of_pos_left (show 0 < t^3 by positivity)).mp
    linarith only [h,hb',hFt,hc1,show 0 ≤ t^3 by positivity]
  have hReal : ∃ K : ℝ, ∀ x : ℝ, ‖q x‖ ≤ K := by
    obtain ⟨B,hBB⟩ := isBounded_iff_forall_norm_le.mp
      ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).image (hq.continuous.comp Complex.continuous_ofReal)).isBounded
    refine ⟨max B (C+a 0+1+J), fun x => ?_⟩
    by_cases hx : x ∈ Icc (-1:ℝ) 1
    · exact (hBB _ ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · have hx1 : 1 ≤ |x| := by
        by_contra! H
        exact hx ⟨(abs_lt.mp H).1.le,(abs_lt.mp H).2.le⟩
      obtain ⟨t,ht,hte⟩ := exists_cube_root_ge_one hx1
      have hneg := hQneg t ht
      rw [hte] at hneg
      apply le_trans _ (le_max_right B (C+a 0+1+J))
      by_cases hx0 : 0 ≤ x
      · rw [abs_of_nonneg hx0, Complex.ofReal_neg, hqneg, norm_neg] at hneg
        exact hneg
      · rw [abs_of_nonpos (le_of_not_ge hx0), neg_neg] at hneg
        exact hneg
  have hqzero : ∀ z, q z = 0 := odd_entire_strip hq hqneg hReal hGrowth
  have hreZero (x : ℝ) : reSeries (residualCoeff a) x = 0 := by
    have h := hqzero (x : ℂ)
    change cmSeries (residualCoeff a) (x:ℂ) = 0 at h
    rw [cmSeries_ofReal] at h
    exact_mod_cast h
  have heq (t : ℝ) (_ht : 1 ≤ t) :
      t*g t = a 0*t - t^4/2 + ∫ u : ℝ in 0..t, u^2*(t^2-u^2)^2*g u := by
    have h := real_residual_identity hs (-(t^3))
    rw [hreZero, mul_zero] at h
    rw [← hD]
    dsimp only [g,f,b]
    linear_combination -t*h
  have ha0 := constant_term_vanishes hg hC heq
  have hcoeff := coeff_zero_of_cmSeries_zero (residual_summable hs) hqzero
  have hev (k : ℕ) : a (2*k) = 0 := by
    induction k with
    | zero => simpa using ha0
    | succ k ih =>
      have hh := hcoeff (2*k+1)
      rw [residualCoeff, ih, mul_zero, sub_zero] at hh
      simpa [Nat.mul_add] using hh
  have hfodd (x : ℝ) : f (-x) = -f x := by
    unfold f reSeries
    rw [← tsum_neg]
    apply tsum_congr
    intro j
    rcases Nat.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
    · simp [show j=2*k by omega, hev]
    · rw [show j=2*k+1 by omega, pow_add, pow_add, pow_one, pow_one, pow_mul, neg_sq, ← pow_mul]
      ring
  let t : ℝ := 2*C+1
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hle : t/2 ≤ f (t^3) := by
    have h := (hs.real_apply (t^3)).le_tsum 1
      (fun j _ => mul_nonneg (ha j) (pow_nonneg (pow_nonneg ht0 _) _))
    have h1 := ho 0
    norm_num [Nat.factorial] at h1
    have hpow : t ≤ t^3 := by simpa using pow_le_pow_right₀ ht (show 1 ≤ 3 by decide)
    dsimp only [f,reSeries]
    rw [h1, pow_one] at h
    linarith only [h,hpow]
  have ho' : |f (-(t^3))| ≤ C := (hC t ht0).trans
    (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.mpr (by nlinarith)))
  rw [hfodd, abs_neg] at ho'
  linarith only [hle, (le_abs_self (f (t^3))).trans ho', show t=2*C+1 by rfl]

end Mo301860

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301860.main) := by
  intro h
  obtain ⟨a,hs,ha,ho,he,hE⟩ := Mo301860.exists_limit_of_target h
  exact Mo301860.no_series_limit hs ha ho he hE
