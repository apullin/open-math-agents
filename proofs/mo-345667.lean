import OMAStatements.S_mo_345667

-- Problem: mo-345667
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace LocalToric

variable {m : ℕ} {K : Type*} [Field K]

noncomputable section

section Toric
open AddMonoidAlgebra

lemma support_adjoin {S : Set (Fin m → ℤ)} (h0 : 0 ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    {x : AddMonoidAlgebra K (Fin m → ℤ)}
    (hx : x ∈ Algebra.adjoin K ((fun u => single u (1 : K)) '' S)) :
    ∀ a, x.coeff a ≠ 0 → a ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    intro a ha
    by_cases h : u = a
    · rwa [← h]
    · simp [Finsupp.single_apply, h] at ha
  | algebraMap r =>
    intro a ha
    change (single 0 r : AddMonoidAlgebra K (Fin m → ℤ)).coeff a ≠ 0 at ha
    by_cases h : 0 = a
    · rwa [← h]
    · simp [Finsupp.single_apply, h] at ha
  | add x y _ _ ihx ihy =>
    intro a ha
    rw [coeff_add, Finsupp.add_apply] at ha
    by_cases h : x.coeff a = 0
    · rw [h, zero_add] at ha
      exact ihy _ ha
    · exact ihx _ h
  | mul x y _ _ ihx ihy =>
    intro a ha
    rw [coeff_mul] at ha
    unfold Finsupp.sum at ha
    obtain ⟨b, hb, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨c, hc, hbc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    by_cases he : b + c = a
    · rw [← he]
      exact hadd b (ihx _ (Finsupp.mem_support_iff.mp hb))
        c (ihy _ (Finsupp.mem_support_iff.mp hc))
    · simp [he] at hbc

def dual (σ : Set (Fin m → ℝ)) : Set (Fin m → ℝ) :=
  {u | ∀ w ∈ σ, 0 ≤ ∑ i, u i * w i}

lemma in_dual (σ : Set (Fin m → ℝ)) (i : Fin m) :
    Pi.single i (1 : ℝ) ∈ dual σ ↔ ∀ w ∈ σ, 0 ≤ w i := by
  simp [dual, Pi.single_apply, ite_mul]

lemma in_toric (K : Type*) [Field K] (σ : Set (Fin m → ℝ)) (i : Fin m) :
    Pi.single i (1 : ℝ) ∈ dual σ ↔
      single (Pi.single i (1 : ℤ)) (1 : K) ∈
        Algebra.adjoin K ((fun u : Fin m → ℤ => single u (1 : K)) ''
          {u | (fun j => (u j : ℝ)) ∈ dual σ}) := by
  have he : (fun j => ((Pi.single i (1 : ℤ) : Fin m → ℤ) j : ℝ)) =
      (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
    funext j
    simp [Pi.single_apply]
  constructor
  · intro hi
    exact Algebra.subset_adjoin ⟨Pi.single i (1 : ℤ), by simpa only [Set.mem_setOf_eq, he] using hi, rfl⟩
  · intro hi
    rw [← he]
    refine support_adjoin ?_ ?_ hi (Pi.single i (1 : ℤ)) (by simp)
    · simp [dual]
    · intro a ha b hb w hw
      simpa [add_mul, Finset.sum_add_distrib] using add_nonneg (ha w hw) (hb w hw)

end Toric

open MvPowerSeries

def wt (w : Fin m → ℝ) (u : Fin m →₀ ℕ) : ℝ := ∑ i, (u i : ℝ) * w i

lemma wt_add (w : Fin m → ℝ) (u v : Fin m →₀ ℕ) :
    wt w (u + v) = wt w u + wt w v := by
  simp [wt, add_mul, Finset.sum_add_distrib]

variable {w : Fin m → ℝ} {f g : MvPowerSeries (Fin m) K}

lemma minimum (hw : ∀ i, 0 ≤ w i) (hf : f ≠ 0) :
    ∃ u, coeff u f ≠ 0 ∧ 0 ≤ wt w u ∧ ∀ v, coeff v f ≠ 0 → wt w u ≤ wt w v := by
  have hm : Monotone (wt w) := by
    intro u v huv
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (huv i)) (hw i)
  let s := {u | coeff u f ≠ 0}
  obtain ⟨u, hu, hmin⟩ := Set.IsPWO.exists_minimalFor (wt w) s
    ((Set.isPWO_of_wellQuasiOrderedLE s).image_of_monotone hm)
    ((ne_zero_iff_exists_coeff_ne_zero f).mp hf)
  refine ⟨u, hu, Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i), ?_⟩
  exact fun v hv => le_total (wt w u) (wt w v) |>.elim id (hmin hv)

lemma nonneg_of_minimum
    (h : ∀ f : MvPowerSeries (Fin m) K, f ≠ 0 →
      ∃ u, coeff u f ≠ 0 ∧ 0 ≤ wt w u ∧ ∀ v, coeff v f ≠ 0 → wt w u ≤ wt w v) :
    ∀ i, 0 ≤ w i := by
  intro i
  have hx : coeff (Finsupp.single i 1) (X i : MvPowerSeries (Fin m) K) ≠ 0 := by
    simp [coeff_X]
  obtain ⟨u, _, hu, hmin⟩ := h (X i)
    ((ne_zero_iff_exists_coeff_ne_zero _).mpr ⟨_, hx⟩)
  simpa [wt, Finsupp.single_apply, ite_mul] using hu.trans (hmin _ hx)

def value (w : Fin m → ℝ) (f : MvPowerSeries (Fin m) K) : ℝ :=
  ⨅ u : {u // coeff u f ≠ 0}, wt w u.1

lemma value_spec (hw : ∀ i, 0 ≤ w i) (hf : f ≠ 0) :
    (∃ u, coeff u f ≠ 0 ∧ wt w u = value w f) ∧
    ∀ v, coeff v f ≠ 0 → value w f ≤ wt w v := by
  obtain ⟨u, hu, _, hmin⟩ := minimum hw hf
  haveI : Nonempty {u // coeff u f ≠ 0} := ⟨⟨u, hu⟩⟩
  have he : value w f = wt w u :=
    ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
      (f := fun v : {v // coeff v f ≠ 0} => wt w v.1)
      (fun v => hmin _ v.2) (fun _ h => ⟨⟨u, hu⟩, h⟩)
  rw [he]
  exact ⟨⟨u, hu, rfl⟩, hmin⟩

lemma value_add_le (hw : ∀ i, 0 ≤ w i) (hf : f ≠ 0) (hg : g ≠ 0) (hs : f + g ≠ 0) :
    min (value w f) (value w g) ≤ value w (f + g) := by
  obtain ⟨u, hu, he⟩ := (value_spec hw hs).1
  rw [← he]
  by_cases h : coeff u f = 0
  · rw [map_add, h, zero_add] at hu
    exact min_le_of_right_le ((value_spec hw hg).2 u hu)
  · exact min_le_of_left_le ((value_spec hw hf).2 u h)

def layer (w : Fin m → ℝ) (f : MvPowerSeries (Fin m) K) : MvPowerSeries (Fin m) K :=
  fun u => if wt w u = value w f then coeff u f else 0

lemma coeff_layer (w : Fin m → ℝ) (f : MvPowerSeries (Fin m) K) (u : Fin m →₀ ℕ) :
    coeff u (layer w f) = if wt w u = value w f then coeff u f else 0 := rfl

lemma layer_ne (hw : ∀ i, 0 ≤ w i) (hf : f ≠ 0) : layer w f ≠ 0 := by
  obtain ⟨u, hu, he⟩ := (value_spec hw hf).1
  apply (ne_zero_iff_exists_coeff_ne_zero _).mpr
  exact ⟨u, by rwa [coeff_layer, if_pos he]⟩

lemma split_product {u : Fin m →₀ ℕ} (hu : coeff u (f * g) ≠ 0) :
    ∃ a b, a + b = u ∧ coeff a f ≠ 0 ∧ coeff b g ≠ 0 := by
  rw [coeff_mul] at hu
  obtain ⟨⟨a, b⟩, hab, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  exact ⟨a, b, Finset.HasAntidiagonal.mem_antidiagonal.mp hab,
    left_ne_zero_of_mul hn, right_ne_zero_of_mul hn⟩

lemma value_mul (hw : ∀ i, 0 ≤ w i) (hf : f ≠ 0) (hg : g ≠ 0) :
    value w (f * g) = value w f + value w g := by
  have F := (value_spec hw hf).2
  have G := (value_spec hw hg).2
  obtain ⟨⟨v, hv, hev⟩, H⟩ := value_spec hw (mul_ne_zero hf hg)
  apply le_antisymm
  · obtain ⟨u, hu⟩ := (ne_zero_iff_exists_coeff_ne_zero _).mp
      (mul_ne_zero (layer_ne hw hf) (layer_ne hw hg))
    obtain ⟨a, b, rfl, ha, hb⟩ := split_product hu
    have he : wt w (a + b) = value w f + value w g := by
      rw [coeff_layer] at ha hb
      rw [wt_add, show wt w a = value w f from Classical.byContradiction fun h => ha (if_neg h),
        show wt w b = value w g from Classical.byContradiction fun h => hb (if_neg h)]
    rw [← he]
    apply H
    convert hu using 1
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hij
    have hij' : i + j = a + b := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change coeff i f * coeff j g = coeff i (layer w f) * coeff j (layer w g)
    rw [coeff_layer, coeff_layer]
    by_cases hi : coeff i f = 0
    · simp [hi]
    by_cases hj : coeff j g = 0
    · simp [hj]
    rw [← hij', wt_add] at he
    have h1 := F i hi
    have h2 := G j hj
    rw [if_pos (show wt w i = value w f by linarith),
      if_pos (show wt w j = value w g by linarith)]
  · obtain ⟨a, b, rfl, ha, hb⟩ := split_product hv
    rw [← hev, wt_add]
    exact add_le_add (F a ha) (G b hb)

section Tropical

def pairing (u : Fin m → ℤ) (w : Fin m → ℝ) : ℝ := ∑ i, (u i : ℝ) * w i

lemma pairing_cont (u : Fin m → ℤ) : Continuous (pairing u) := by
  unfold pairing
  fun_prop

lemma pairing_smul (u : Fin m → ℤ) (c : ℝ) (w : Fin m → ℝ) :
    pairing u (c • w) = c * pairing u w := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pairing_add (u : Fin m → ℤ) (x y : Fin m → ℝ) :
    pairing u (x + y) = pairing u x + pairing u y := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

variable (S : Finset (Fin m → ℤ))

def cell (p : (Fin m → ℤ) × (Fin m → ℤ)) : Set (Fin m → ℝ) :=
  {w | pairing p.1 w = pairing p.2 w ∧ ∀ u ∈ S, pairing p.1 w ≤ pairing u w}

lemma cell_closed (p : (Fin m → ℤ) × (Fin m → ℤ)) : IsClosed (cell S p) := by
  rw [cell, Set.setOf_and, Set.setOf_forall]
  refine (isClosed_eq (pairing_cont _) (pairing_cont _)).inter (isClosed_iInter fun u => ?_)
  rw [Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_le (pairing_cont _) (pairing_cont _)

lemma cell_smul (p : (Fin m → ℤ) × (Fin m → ℤ)) (c : ℝ) (hc : 0 ≤ c) :
    ∀ w ∈ cell S p, c • w ∈ cell S p := by
  rintro w ⟨he, hm⟩
  constructor
  · rw [pairing_smul, pairing_smul, he]
  · intro u hu
    rw [pairing_smul, pairing_smul]
    exact mul_le_mul_of_nonneg_left (hm u hu) hc

lemma cell_convex (p : (Fin m → ℤ) × (Fin m → ℤ)) : Convex ℝ (cell S p) := by
  intro x hx y hy a b ha hb _
  obtain ⟨ex, mx⟩ := cell_smul S p a ha x hx
  obtain ⟨ey, my⟩ := cell_smul S p b hb y hy
  constructor
  · rw [pairing_add, pairing_add, ex, ey]
  · intro u hu
    rw [pairing_add, pairing_add]
    exact add_le_add (mx u hu) (my u hu)

def corners : Set (Fin m → ℝ) :=
  {w | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ pairing a w = pairing b w ∧
    ∀ u ∈ S, pairing a w ≤ pairing u w}

lemma corners_empty (hs : S.Nonempty) : corners S = ∅ ↔ S.card = 1 := by
  constructor
  · intro he
    have hp := Finset.card_pos.mpr hs
    by_contra h
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have hz : (0 : Fin m → ℝ) ∈ corners S :=
      ⟨a, ha, b, hb, hab, by simp [pairing], by simp [pairing]⟩
    exact Set.eq_empty_iff_forall_notMem.mp he _ hz
  · intro hc
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro w ⟨a, ha, b, hb, hab, _⟩
    exact (ne_of_gt (Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩)) hc

lemma corners_union :
    ∃ s : Finset (Set (Fin m → ℝ)),
      (∀ C ∈ s, IsClosed C ∧ Convex ℝ C ∧ ∀ c : ℝ, 0 ≤ c → ∀ w ∈ C, c • w ∈ C) ∧
      corners S = ⋃ C ∈ s, C := by
  classical
  refine ⟨S.offDiag.image (cell S), ?_, ?_⟩
  · intro C hC
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨cell_closed S p, cell_convex S p, cell_smul S p⟩
  · ext w
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨a, ha, b, hb, hab, he, hm⟩
      exact ⟨cell S (a,b), Finset.mem_image.mpr
        ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩, he, hm⟩
    · rintro ⟨C, hc, hw⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
      exact ⟨p.1, ha, p.2, hb, hab, hw.1, hw.2⟩

end Tropical

end
end LocalToric

open LocalToric

theorem OMA.solution : type_of% @OMA.S_mo_345667.main := by
  intro m K _
  intro dotR dotZ dotN dualCone toricAlg trop
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    constructor
    · constructor
      · exact fun h i => (in_dual σ i).mpr fun w hw => h w hw i
      · exact fun h w hw i => (in_dual σ i).mp (h i) w hw
    · exact forall_congr' (in_toric K σ)
  · intro w
    exact ⟨fun hw _ hf => minimum hw hf, nonneg_of_minimum (K := K)⟩
  · intro w hw f g hf hg
    exact ⟨value_mul hw hf hg, value_add_le hw hf hg⟩
  · intro f hf
    have hs := Finsupp.support_nonempty_iff.mpr
      (mt AddMonoidAlgebra.coeff_eq_zero.mp hf)
    have h := corners_union f.coeff.support
    obtain ⟨s, hc, he⟩ := h
    change trop f = ⋃ C ∈ s, C at he
    refine ⟨?_, ?_, ⟨s, hc, he⟩, corners_empty _ hs⟩
    · rw [he]
      exact isClosed_biUnion_finset fun C hC => (hc C hC).1
    · rw [he]
      intro c hpos w hw
      obtain ⟨C, hC, hwC⟩ := Set.mem_iUnion₂.mp hw
      exact Set.mem_iUnion₂.mpr ⟨C, hC, (hc C hC).2.2 c hpos.le w hwC⟩
