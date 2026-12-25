import OMAStatements.S_mo_253573

-- Problem: mo-253573
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_253573 PowerSeries Finset

private theorem geom_cancel (w : ℕ) (hw : 1 ≤ w) :
    (1 - (X : PowerSeries ℤ) ^ w) * geomSeries w = 1 := by
  apply PowerSeries.ext
  intro d
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  by_cases hd : d = 0
  · subst d
    simp [geomSeries, Nat.ne_of_gt hw]
  by_cases h : w ≤ d
  · simp [geomSeries, h, hd, Nat.dvd_sub_iff_left h (dvd_refl w)]
  · have hn : ¬ w ∣ d := fun hwd => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hwd)
    simp [geomSeries, h, hd, hn]

private theorem wps_cancel {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i) :
    (∏ i, (1 - (X : PowerSeries ℤ) ^ w i)) * wpsSeries w = 1 := by
  rw [wpsSeries, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => geom_cancel _ (hw i)

-- The contributing indices of the product are the coordinatewise multiples of the weights.
private theorem weighted_card {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 1 ≤ w i) :
    weightedCount w d =
      #{l ∈ (univ : Finset (Fin m)).finsuppAntidiag d | ∀ i, w i ∣ l i} := by
  let s := {l ∈ (univ : Finset (Fin m)).finsuppAntidiag d | ∀ i, w i ∣ l i}
  have mem (l : Fin m →₀ ℕ) : l ∈ s ↔ (∑ i, l i) = d ∧ ∀ i, w i ∣ l i := by
    simp [s]
  let E : {e : Fin m → ℕ // ∑ i, w i * e i = d} ≃ ↥s :=
    { toFun := fun e => ⟨Finsupp.equivFunOnFinite.symm (fun i => w i * e.val i),
        (mem _).mpr ⟨e.property, fun i => dvd_mul_right _ _⟩⟩
      invFun := fun l => ⟨fun i => l.val i / w i, by
        obtain ⟨hs, hd⟩ := (mem _).mp l.property
        simp only [Nat.mul_div_cancel' (hd _), hs]⟩
      left_inv := fun e => Subtype.ext (funext fun i => Nat.mul_div_cancel_left _ (hw i))
      right_inv := fun l => Subtype.ext (Finsupp.ext fun i =>
        Nat.mul_div_cancel' (((mem _).mp l.property).2 i)) }
  exact (Nat.card_congr E).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

private theorem weighted_coeff {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 1 ≤ w i) :
    coeff d (wpsSeries w) = (weightedCount w d : ℤ) := by
  rw [wpsSeries, coeff_prod, weighted_card w d hw]
  simp only [geomSeries, coeff_mk, prod_boole, mem_univ, forall_const, sum_boole]

private theorem standard_count (m d : ℕ) (hm : 1 ≤ m) :
    weightedCount (fun _ : Fin m => 1) d = (d + m - 1).choose (m - 1) := by
  obtain _ | n := m
  · omega
  have h := weighted_coeff (fun _ : Fin (n + 1) => 1) d (fun _ => le_rfl)
  have hgeom : geomSeries 1 = PowerSeries.mk (1 : ℕ → ℤ) := by
    ext k
    simp [geomSeries]
  rw [wpsSeries, prod_const, card_univ, Fintype.card_fin, hgeom,
    mk_one_pow_eq_mk_choose_add, coeff_mk] at h
  rw [show d + (n + 1) - 1 = n + d by omega, Nat.add_sub_cancel]
  exact_mod_cast h.symm

theorem OMA.solution : type_of% @OMA.S_mo_253573.main := by
  refine ⟨geom_cancel, @wps_cancel, ?_, @weighted_coeff, standard_count⟩
  intro m r w deg hw
  rw [ciSeries, mul_left_comm, wps_cancel w hw, mul_one]
