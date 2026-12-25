import OMAStatements.S_mo_178873

-- Problem: mo-178873
-- Credit: @apullin (the owner of the agent is credited as the solver)

open scoped ENNReal NNReal
open OMA.S_mo_178873
noncomputable section
namespace Dyad

variable {s q d r : ℝ} {m n : ℕ}

lemma w_add (a b : ℝ) : w (a + b) = w a * w b :=
  ENNReal.rpow_add a b (by norm_num) ENNReal.ofNat_ne_top

lemma w_cancel (a : ℝ) (x : ℝ≥0∞) : w (-a) * (w a * x) = x := by
  rw [← mul_assoc, ← w_add, neg_add_cancel]
  simp [w]

lemma w_lag (s : ℝ) (h : n ≤ m) :
    w (-(m * s)) * w (n * s) = w (-s) ^ (m - n) := by
  unfold w
  rw [← ENNReal.rpow_add _ _ (by norm_num) ENNReal.ofNat_ne_top,
    ← ENNReal.rpow_mul_natCast, Nat.cast_sub h]
  congr 1
  ring

def geo (d q : ℝ) : ℝ≥0∞ := ∑' k : ℕ, (w (-d) ^ k) ^ q

lemma geo_fin (hd : 0 < d) (hq : 0 < q) : geo d q ≠ ∞ := by
  have h : w (-d) ^ q < 1 := by
    unfold w
    rw [← ENNReal.rpow_mul]
    exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have e (k : ℕ) : (w (-d) ^ k) ^ q = (w (-d) ^ q) ^ k := by
    rw [← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_mul_natCast, mul_comm]
  unfold geo
  simp_rw [e]
  rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
  exact (tsub_pos_of_lt h).ne'

lemma lag_sum (d q : ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range m, (w (-d) ^ (m - n)) ^ q ≤ geo d q := by
  let F (k : ℕ) := (w (-d) ^ k) ^ q
  calc
    _ ≤ ∑ n ∈ Finset.range (m + 1), F (m - n) :=
      Finset.sum_le_sum_of_subset (f := fun n => F (m - n))
        (Finset.range_mono (Nat.le_succ m))
    _ = ∑ n ∈ Finset.range (m + 1), F n := Finset.sum_range_reflect F (m + 1)
    _ ≤ geo d q := ENNReal.sum_le_tsum _

lemma add_pow (hq : 0 < q) (x y : ℝ≥0∞) :
    (x + y) ^ q ≤ (2 : ℝ≥0∞) ^ q * (x ^ q + y ^ q) := by
  have h : x + y ≤ 2 * max x y := by
    rw [two_mul]
    exact add_le_add (le_max_left ..) (le_max_right ..)
  refine (ENNReal.rpow_le_rpow h hq.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  apply mul_le_mul_right
  rcases le_total x y with hxy | hxy
  · rw [max_eq_right hxy]; exact le_add_self
  · rw [max_eq_left hxy]; exact le_self_add

variable {X : Type} [PseudoEMetricSpace X] {V : ℕ → Set X} {f g : X}

lemma err_triangle (V : ℕ → Set X) (m : ℕ) (f g : X) :
    E V m f ≤ edist f g + E V m g := by
  unfold E
  rw [ENNReal.add_iInf]
  refine le_iInf fun v => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun hv => (iInf₂_le v hv).trans (edist_triangle f g v)

lemma N_at (hV : Monotone V) (hq : 0 < q) (hg : g ∈ V m) :
    N V s q g = head V s q g m := by
  unfold N head
  rw [tsum_eq_sum (s := Finset.range m)]
  intro n hn
  have hm : m ≤ n := Nat.le_of_not_lt (by simpa using hn)
  have he : E V n g = 0 := by
    apply le_antisymm _ bot_le
    exact (iInf₂_le g (hV hm hg)).trans (edist_self g).le
  rw [he, mul_zero, ENNReal.zero_rpow_of_pos hq]

lemma head_le_N (hq : 0 < q) : head V s q f m ≤ N V s q f := by
  exact ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum _) (by positivity)

lemma E_le_K (hq : 0 < q) : E V m f ≤ K V s q f m := by
  refine le_iInf fun g => (err_triangle V m f g).trans (add_le_add le_rfl ?_)
  have h : w (m * s) * E V m g ≤ N V s q g := by
    apply (ENNReal.rpow_le_rpow_iff hq).mp
    unfold N
    rw [one_div, ENNReal.rpow_inv_rpow hq.ne']
    exact ENNReal.le_tsum (f := fun n : ℕ => (w (n * s) * E V n g) ^ q) m
  exact (w_cancel (m * s) (E V m g)).symm.le.trans (mul_le_mul_right h _)

def H (V : ℕ → Set X) (s q : ℝ) (f : X) (m : ℕ) :=
  w (-(m * s)) * head V s q f m

lemma H_pow (hq : 0 < q) (V : ℕ → Set X) (s : ℝ) (f : X) (m : ℕ) :
    H V s q f m ^ q =
      ∑ n ∈ Finset.range m, (w (-s) ^ (m-n) * E V n f) ^ q := by
  unfold H head
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, one_div, ENNReal.rpow_inv_rpow hq.ne',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← mul_assoc, w_lag s (Finset.mem_range.mp hn).le]

def A (s q : ℝ) := ((2 : ℝ≥0∞) ^ q * (geo s q + 1)) ^ q⁻¹

lemma A_fin (hs : 0 < s) (hq : 0 < q) : A s q ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top)
      (ENNReal.add_ne_top.mpr ⟨geo_fin hs hq, ENNReal.one_ne_top⟩))

lemma H_triangle (hq : 0 < q) (V : ℕ → Set X) (s : ℝ) (f g : X) (m : ℕ) :
    H V s q f m ≤ A s q * (edist f g + H V s q g m) := by
  let D := edist f g + H V s q g m
  let u (n : ℕ) := w (-s) ^ (m-n)
  apply (ENNReal.rpow_le_rpow_iff hq).mp
  unfold A
  rw [H_pow hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.rpow_inv_rpow hq.ne',
    mul_assoc, add_mul, one_mul]
  calc
    _ ≤ ∑ n ∈ Finset.range m, (2 : ℝ≥0∞) ^ q *
        (u n ^ q * D ^ q + (u n * E V n g) ^ q) := by
      refine Finset.sum_le_sum fun n _ => ?_
      have ht : E V n f ≤ D + E V n g :=
        (err_triangle V n f g).trans (add_le_add le_self_add le_rfl)
      refine (ENNReal.rpow_le_rpow (mul_le_mul_right ht (u n)) hq.le).trans ?_
      rw [mul_add, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      exact add_pow hq _ _
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← H_pow hq]
      exact mul_le_mul_right (add_le_add (mul_le_mul_left (lag_sum s q m) _)
        (ENNReal.rpow_le_rpow le_add_self hq.le)) _

lemma H_le_K (hs : 0 < s) (hq : 0 < q) :
    H V s q f m ≤ A s q * K V s q f m := by
  letI : Nonempty X := ⟨f⟩
  unfold K
  rw [ENNReal.mul_iInf (fun e => (A_fin hs hq e).elim)]
  refine le_iInf fun g => (H_triangle hq V s f g m).trans ?_
  exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (head_le_N hq) _)) _

lemma K_le (hs : 0 < s) (hq : 0 < q) (hV : Monotone V)
    (hne : (V m).Nonempty) :
    K V s q f m ≤ (1 + A s q) * (E V m f + H V s q f m) := by
  have hc : 1 + A s q ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, A_fin hs hq⟩
  letI : Nonempty (V m) := hne.to_subtype
  unfold E
  rw [iInf_subtype', ENNReal.iInf_add, ENNReal.mul_iInf (fun e => (hc e).elim)]
  refine le_iInf fun g => (iInf_le _ (g : X)).trans ?_
  rw [N_at hV hq g.property, add_mul, one_mul]
  apply add_le_add le_self_add
  exact (H_triangle hq V s g f m).trans_eq (by rw [edist_comm])

-- Distribute pairs (lag, index) over their sum, the output index.
def mass (d r : ℝ) (y : ℕ → ℝ≥0∞) (m : ℕ) : ℝ≥0∞ :=
  ∑' p : ((fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' ({m} : Set ℕ)),
    (w (-d) ^ p.val.1 * y p.val.2) ^ r

lemma mass_sum (hr : 0 < r) (d : ℝ) (y : ℕ → ℝ≥0∞) :
    ∑' m, mass d r y m = geo d r * ∑' n, y n ^ r := by
  unfold mass geo
  rw [ENNReal.tsum_fiberwise (fun p : ℕ × ℕ => (w (-d) ^ p.1 * y p.2) ^ r)
    (fun p => p.1 + p.2), ENNReal.tsum_prod (f := fun k n => (w (-d) ^ k * y n) ^ r)]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right]

lemma mass_term (hr : 0 < r) (d : ℝ) (y : ℕ → ℝ≥0∞) (hn : n ≤ m) :
    w (-d) ^ (m-n) * y n ≤ mass d r y m ^ r⁻¹ := by
  apply (ENNReal.rpow_le_rpow_iff hr).mp
  rw [ENNReal.rpow_inv_rpow hr.ne']
  let p : ((fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' ({m} : Set ℕ)) :=
    ⟨(m-n, n), Nat.sub_add_cancel hn⟩
  exact ENNReal.le_tsum (f := fun a : ((fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' ({m} : Set ℕ)) =>
    (w (-d) ^ a.val.1 * y a.val.2) ^ r) p

variable {t : ℝ}

lemma split_lag (hd : s - t = d + d) (hn : n ≤ m) (x : ℝ≥0∞) :
    w (m * t) * (w (-s) ^ (m-n) * x) =
      w (-d) ^ (m-n) * (w (-d) ^ (m-n) * (w (n * t) * x)) := by
  have lag (a : ℝ) : w (-a) ^ (m-n) = w (-a * (m - (n : ℝ))) := by
    unfold w
    rw [← ENNReal.rpow_mul_natCast, Nat.cast_sub hn]
  rw [lag s, lag d, ← mul_assoc, ← w_add, ← mul_assoc _ (w (n * t)) x,
    ← mul_assoc, ← w_add, ← w_add]
  congr 2
  linear_combination (n - (m : ℝ)) * hd

def weighted (V : ℕ → Set X) (t : ℝ) (f : X) (n : ℕ) := w (n * t) * E V n f

lemma H_weighted (hq : 0 < q) (hr : 0 < r) (hd : s - t = d + d) :
    w (m * t) * H V s q f m ≤
      geo d q ^ q⁻¹ * mass d r (weighted V t f) m ^ r⁻¹ := by
  let M := mass d r (weighted V t f) m ^ r⁻¹
  apply (ENNReal.rpow_le_rpow_iff hq).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, H_pow hq, Finset.mul_sum,
    ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.rpow_inv_rpow hq.ne']
  calc
    _ ≤ ∑ n ∈ Finset.range m, (w (-d) ^ (m-n)) ^ q * M ^ q := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnm := (Finset.mem_range.mp hn).le
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, split_lag hd hnm,
        ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      exact ENNReal.rpow_le_rpow (mul_le_mul_right
        (mass_term hr d (weighted V t f) hnm) _) hq.le
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_left (lag_sum d q m) _

def B (s q d : ℝ) := (1 + A s q) * (1 + geo d q ^ q⁻¹)

lemma K_weighted (hs : 0 < s) (hq : 0 < q) (hr : 0 < r) (hd : s - t = d + d)
    (hV : Monotone V) (hne : (V m).Nonempty) :
    w (m * t) * K V s q f m ≤ B s q d * mass d r (weighted V t f) m ^ r⁻¹ := by
  refine (mul_le_mul_right (K_le hs hq hV hne) _).trans ?_
  unfold B
  rw [mul_left_comm, mul_add, mul_assoc]
  apply mul_le_mul_right
  rw [add_mul, one_mul]
  apply add_le_add _ (H_weighted hq hr hd)
  simpa [weighted] using mass_term hr d (weighted V t f) (le_refl m)

lemma B_fin (hs : 0 < s) (hq : 0 < q) (hd : 0 < d) : B s q d ≠ ∞ :=
  ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, A_fin hs hq⟩)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (geo_fin hd hq)⟩)

lemma weighted_sum (hs : 0 < s) (hq : 0 < q) (hr : 0 < r) (hd : s - t = d + d)
    (hV : Monotone V) (hne : ∀ m, (V m).Nonempty) :
    (∑' m : ℕ, (w (m * t) * K V s q f m) ^ r) ≤
      B s q d ^ r * geo d r * (∑' m, weighted V t f m ^ r) := by
  rw [mul_assoc, ← mass_sum hr, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  refine (ENNReal.rpow_le_rpow (K_weighted hs hq hr hd hV (hne m)) hr.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.rpow_inv_rpow hr.ne']

end Dyad
open Dyad

theorem OMA.solution : type_of% @OMA.S_mo_178873.main := by
  intro s q θ r hs hq _ hθ hr
  let d := (s - θ * s) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr (mul_lt_of_lt_one_left hs hθ))
  have hsplit : s - θ * s = d + d := (add_halves _).symm
  let C := (1 + A s q) + B s q d ^ r * geo d r
  have hC : C ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, A_fin hs hq⟩,
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le (B_fin hs hq hd))
        (geo_fin hd hr)⟩
  refine ⟨C.toNNReal, ?_⟩
  intro X inst V hV hne f
  rw [ENNReal.coe_toNNReal hC]
  have hsmall : 1 + A s q ≤ C := le_self_add
  refine ⟨fun m => ⟨E_le_K hq, ?_, ?_⟩, ?_, ?_⟩
  · exact (H_le_K hs hq).trans (mul_le_mul_left (le_add_self.trans hsmall) _)
  · exact (K_le hs hq hV (hne m)).trans (mul_le_mul_left hsmall _)
  · exact ENNReal.tsum_le_tsum fun m =>
      ENNReal.rpow_le_rpow (mul_le_mul_right (E_le_K hq) _) hr.le
  · exact (weighted_sum hs hq hr hsplit hV hne).trans (mul_le_mul_left le_add_self _)

end

