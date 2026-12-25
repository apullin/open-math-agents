import OMAStatements.S_mo_471418

-- Problem: mo-471418
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Filter Finset

private lemma cube_increment {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : b ^ 3 = a ^ 3 + 1) (ht : t = b - a) :
    1 - t ^ 3 = 3 * a * b * t ∧ 0 < t ∧ t ≤ 1 / (3 * a ^ 2) := by
  have hab : a < b := lt_of_pow_lt_pow_left₀ 3 hb.le (by linarith)
  have hp : 0 < t := ht.symm ▸ sub_pos.mpr hab
  have he : 1 - t ^ 3 = 3 * a * b * t := by rw [ht]; linarith
  refine ⟨he, hp, (le_div_iff₀ (by positivity)).2 ?_⟩
  calc
    t * (3 * a ^ 2) = 3 * a * a * t := by ring
    _ ≤ 3 * a * b * t := by gcongr
    _ ≤ 1 := by rw [← he]; exact sub_le_self _ (by positivity)

private lemma cube_bound {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (h : t ≤ 1 / (3 * x ^ (2 / 3 : ℝ))) :
    t ^ 3 ≤ 1 / 27 * (1 / x ^ 2) := by
  refine (pow_le_pow_left₀ ht.le h 3).trans_eq ?_
  rw [div_pow, mul_pow, ← Real.rpow_mul_natCast hx.le]
  norm_num
  ring

private lemma basel_bound :
    HasSum (fun k : ℕ => (1 : ℝ) / 27 * (1 / (k + 1 : ℝ) ^ 2))
      (Real.pi ^ 2 / 162) := by
  have h := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).mul_left (1 / 27 : ℝ)
  rw [show Real.pi ^ 2 / 162 = 1 / 27 * (Real.pi ^ 2 / 6) by ring]
  simpa using h

private lemma prod_enclosure {f g : ℕ → ℝ} {s : ℝ}
    (hf : ∀ k, 0 < f k ∧ f k < 1) (hg : ∀ k, 1 - f k ≤ g k)
    (hs : HasSum g s) (hp : Multipliable f) :
    1 - s ≤ ∏' k, f k ∧ ∏' k, f k < 1 := by
  have hlim := hp.hasProd.tendsto_prod_nat
  constructor
  · refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hs.tendsto_sum_nat)
      hlim (Eventually.of_forall ?_)
    intro n
    change 1 - ∑ k ∈ range n, g k ≤ ∏ k ∈ range n, f k
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, prod_range_succ]
      have hu : ∏ k ∈ range n, f k ≤ 1 :=
        prod_le_one (fun i _ => (hf i).1.le) (fun i _ => (hf i).2.le)
      nlinarith [hg n, (hf n).2]
  · refine lt_of_le_of_lt (le_of_tendsto hlim ?_) (hf 0).2
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : {0} ⊆ range n := singleton_subset_iff.mpr (mem_range.mpr hn)
    simpa using prod_le_prod_of_subset_of_le_one h
      (fun i _ => (hf i).1.le) (fun i _ _ => (hf i).2.le)

theorem OMA.solution : type_of% @OMA.S_mo_471418.main := by
  intro a t f ha ht hf
  have apos (k : ℕ) : 0 < a k := by rw [ha]; positivity
  have acube (k : ℕ) : a k ^ 3 = (k : ℝ) + 1 := by
    rw [ha]
    dsimp only
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hstep (k : ℕ) := cube_increment (apos k) (apos (k + 1))
    (by rw [acube, acube]; push_cast; ring) (show t k = _ from congrFun ht k)
  have he (k : ℕ) : f k = 3 * a k * a (k + 1) * t k := by
    rw [hf]
    exact (hstep k).1
  have hbound (k : ℕ) :
      0 < t k ∧ t k ≤ 1 / (3 * (k + 1 : ℝ) ^ (2 / 3 : ℝ)) := by
    have hs := (hstep k).2
    rw [ha] at hs
    dsimp only at hs
    rw [← Real.rpow_mul_natCast (by positivity)] at hs
    norm_num at hs ⊢
    exact hs
  have hpos (k : ℕ) : 0 < f k ∧ f k < 1 := by
    have hp := (hbound k).1
    constructor
    · rw [he]
      exact mul_pos (mul_pos (mul_pos (by norm_num) (apos k)) (apos _)) hp
    · rw [hf]
      exact sub_lt_self _ (pow_pos hp _)
  have hmaj (k : ℕ) := cube_bound (by positivity : 0 < (k : ℝ) + 1)
    (hbound k).1 (hbound k).2
  have hs : Summable (fun k => t k ^ 3) :=
    Summable.of_nonneg_of_le (fun k => (pow_pos (hbound k).1 _).le) hmaj basel_bound.summable
  have hm : Multipliable f := by
    rw [hf]
    simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs.neg
  refine ⟨he, hbound, hpos, hs, hm, prod_enclosure hpos ?_ basel_bound hm⟩
  intro k
  rw [hf]
  simpa using hmaj k
