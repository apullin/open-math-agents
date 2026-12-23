import OMAStatements.S_mo_182136

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal NNReal unitInterval

namespace Removal

variable {X : Type} [MetricSpace X]

lemma tile {d : ℝ} (hd : 0 ≤ d) {δ : ℝ≥0∞}
    (μ : OuterMeasure (X × I)) (hμ : ∀ t, ediam t ≤ δ → μ t ≤ ediam t ^ (d+1))
    (s : Set X) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : ediam s ≤ ENNReal.ofReal r) (hrδ : ENNReal.ofReal r ≤ δ) :
    μ (Prod.fst ⁻¹' s) ≤ 2 * ENNReal.ofReal r ^ d := by
  let N := ⌊1 / r⌋₊ + 1
  let T (i : Fin N) : Set (X × I) :=
    {p | p.1 ∈ s ∧ (i.val : ℝ) * r ≤ p.2.val ∧ p.2.val ≤ (i.val + 1 : ℝ) * r}
  have hcov : Prod.fst ⁻¹' s ⊆ ⋃ i, T i := by
    intro p hp
    have hl := Nat.floor_mono (div_le_div_of_nonneg_right p.2.property.2 hr.le)
    exact mem_iUnion.mpr ⟨⟨⌊p.2.val / r⌋₊, Nat.lt_succ_of_le hl⟩, hp,
      (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg p.2.property.1 hr.le)),
      ((div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)).le⟩
  have ht (i : Fin N) : ediam (T i) ≤ ENNReal.ofReal r := by
    refine ediam_le fun x hx y hy => ?_
    rw [Prod.edist_eq]
    refine max_le (ediam_le_iff.mp hs _ hx.1 _ hy.1) ?_
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    rcases hx with ⟨_, h1, h2⟩
    rcases hy with ⟨_, h3, h4⟩
    rw [abs_le]
    constructor <;> linarith
  have hN : (N : ℝ≥0∞) * ENNReal.ofReal r ≤ 2 := by
    have aux : (N : ℝ) * r ≤ 2 := by
      have hf := (le_div_iff₀ hr).mp (Nat.floor_le (show 0 ≤ 1 / r by positivity))
      unfold N
      push_cast
      linarith
    simpa [ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal aux
  refine (measure_mono hcov).trans ((measure_iUnion_fintype_le μ T).trans ?_)
  calc
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal r ^ (d+1) :=
      Finset.sum_le_sum fun i _ => (hμ _ ((ht i).trans hrδ)).trans
        (ENNReal.rpow_le_rpow (ht i) (by linarith))
    _ = (N : ℝ≥0∞) * ENNReal.ofReal r * ENNReal.ofReal r ^ d := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.rpow_add_of_nonneg d 1 hd zero_le_one, ENNReal.rpow_one, mul_comm _ (ENNReal.ofReal r), mul_assoc]
    _ ≤ _ := mul_le_mul_left hN _

lemma null_cylinder [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {d : ℝ} (hd : 0 ≤ d) {A : Set X} (ha : μH[d] A = 0) :
    μH[d+1] ((Prod.fst : X × I → X) ⁻¹' A) = 0 := by
  unfold Measure.hausdorffMeasure at *
  rw [← OuterMeasure.coe_mkMetric]
  simp only [OuterMeasure.mkMetric, OuterMeasure.mkMetric', OuterMeasure.iSup_apply]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun δ hδ => ?_)
  let μ := OuterMeasure.mkMetric'.pre (fun t : Set (X × I) => ediam t ^ (d+1)) δ
  have hμ (t) (h : ediam t ≤ δ) : μ t ≤ ediam t ^ (d+1) :=
    OuterMeasure.mkMetric'.pre_le h
  have H : OuterMeasure.map Prod.fst μ ≤
      OuterMeasure.mkMetric ((2 : ℝ≥0∞) • (fun r : ℝ≥0∞ => r ^ d)) := by
    apply OuterMeasure.le_mkMetric _ _ (min δ 1) (by positivity)
    intro s hs
    change μ (Prod.fst ⁻¹' s) ≤ 2 * ediam s ^ d
    obtain ⟨hsδ, hs1⟩ := le_min_iff.mp hs
    rcases eq_or_ne (ediam s) 0 with hz | hz
    · rw [hz]
      have ht : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (ENNReal.continuous_ofReal.continuousWithinAt
          (s := Ioi 0) (x := 0)).tendsto
      apply ge_of_tendsto (ENNReal.Tendsto.const_mul
        (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp ht) (Or.inr (by norm_num)))
      filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hδ),
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
        with r hr hδr hr1
      exact tile hd μ hμ s hr hr1.le (by simp [hz]) hδr.le
    · have htop := ne_of_lt (lt_of_le_of_lt hs1 ENNReal.one_lt_top)
      have hh := tile hd μ hμ s (ENNReal.toReal_pos hz htop)
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hs1)
        (by rw [ENNReal.ofReal_toReal htop]) (by rwa [ENNReal.ofReal_toReal htop])
      rwa [ENNReal.ofReal_toReal htop] at hh
  rw [OuterMeasure.mkMetric_smul _ (by norm_num) (by norm_num)] at H
  refine (H A).trans ?_
  rw [OuterMeasure.smul_apply, smul_eq_mul]
  rw [OuterMeasure.coe_mkMetric, ha, mul_zero]

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {A M : Set (Space n)}

set_option maxHeartbeats 1200000 in
lemma translate (hn : 2 ≤ n) (ha : μH[(n : ℝ) - 2] A = 0)
    {g : I × I → Space n} {K : ℝ≥0} (hg : LipschitzWith K g)
    {ε : ℝ} (he : 0 < ε) :
    ∃ v ∈ ball (0 : Space n) ε, ∀ p, g p + v ∉ A := by
  have hd : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hn)
  let S : Set ((Space n × I) × I) := Prod.fst ⁻¹' (Prod.fst ⁻¹' A)
  have hS : μH[(n : ℝ)] S = 0 := by
    have h := null_cylinder (X := Space n × I) (add_nonneg hd zero_le_one) (null_cylinder (X := Space n) hd ha)
    rwa [show (n : ℝ) - 2 + 1 + 1 = n by ring] at h
  let F (z : (Space n × I) × I) := z.1.1 - g (z.1.2, z.2)
  have hf : LipschitzWith 1 (fun z : (Space n × I) × I => z.1.1) := by
    intro x y
    simp only [ENNReal.coe_one, one_mul, Prod.edist_eq]
    exact le_max_of_le_left (le_max_left _ _)
  have hp : LipschitzWith 1 (fun z : (Space n × I) × I => (z.1.2, z.2)) := by
    intro x y
    simp only [ENNReal.coe_one, one_mul, Prod.edist_eq]
    exact max_le_max (le_max_right _ _) le_rfl
  have hF : LipschitzWith (1 + K * 1) F := hf.sub (hg.comp hp)
  have hz : μH[(n : ℝ)] (F '' S) ≤ 0 := by
    simpa [hS] using hF.hausdorffMeasure_image_le (d := n) (by positivity) S
  have hpos : 0 < μH[(n : ℝ)] (ball (0 : Space n) ε) := by
    simpa [Space] using measure_ball_pos μH[Module.finrank ℝ (Space n)] (0 : Space n) he
  obtain ⟨v, hv, h⟩ := Set.not_subset.mp
    (show ¬ ball (0 : Space n) ε ⊆ F '' S from fun H => hpos.not_ge ((measure_mono H).trans hz))
  refine ⟨v, hv, fun p hbad => h ⟨((g p + v, p.1), p.2), hbad, ?_⟩⟩
  exact add_sub_cancel_left _ _

lemma approxSquare {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : I × I → E} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ (g : I × I → E) (K : ℝ≥0), LipschitzWith K g ∧ ∀ p, dist (g p) (f p) < ε := by
  let c := Set.projIcc (0 : ℝ) 1 zero_le_one
  let F (z : ℝ × ℝ) := f (c z.1, c z.2)
  have hc : Continuous c := continuous_projIcc
  have hF : Continuous F := hf.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
  obtain ⟨g, hg, hdist, _⟩ := hF.exists_contDiff_approx 1
    (ε := fun _ => ε) continuous_const (fun _ => he)
  obtain ⟨K, hK⟩ := hg.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨fun p => g (p.1.val, p.2.val), K, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro x y
    exact hK.dist_le_mul _ ⟨x.1.property, x.2.property⟩ _ ⟨y.1.property, y.2.property⟩
  · intro p
    simpa [F, c, Set.projIcc_val] using hdist (p.1.val, p.2.val)

lemma glueSquare {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U A : Set E} (hu : IsOpen U) (ha : IsClosed A)
    {f : I × I → E} (hf : Continuous f) (hU : ∀ p, f p ∈ U)
    {B : Set (I × I)} (hb : IsClosed B) (hs : ∀ p ∈ B, f p ∉ A)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ g : I × I → E,
      Continuous g ∧ (∀ p, dist (g p) (f p) < ε) ∧ ∀ p, g p ∉ A) :
    ∃ g : I × I → E, Continuous g ∧ (∀ p, g p ∈ U \ A) ∧ EqOn g f B := by
  obtain ⟨r, hr, hru⟩ := (isCompact_range hf).exists_thickening_subset_open hu
    (range_subset_iff.mpr hU)
  obtain ⟨δ, hδ, hδa⟩ := (hb.isCompact.image hf).exists_thickening_subset_open
    ha.isOpen_compl (image_subset_iff.mpr hs)
  let V := f ⁻¹' thickening (δ / 2) (f '' B)
  have hv : IsOpen V := isOpen_thickening.preimage hf
  have hBV : B ⊆ V := fun p hp =>
    self_subset_thickening (half_pos hδ) _ (mem_image_of_mem f hp)
  obtain ⟨w, hw0, hw1, hw⟩ := exists_continuous_zero_one_of_isClosed
    hb hv.isClosed_compl (disjoint_compl_right_iff_subset.mpr hBV)
  obtain ⟨g, hg, hgf, hga⟩ := happrox (min r (δ / 2)) (by positivity)
  let G (p : I × I) := w p • (g p - f p) + f p
  have hd (p) : dist (G p) (f p) < min r (δ / 2) := by
    unfold G
    rw [dist_eq_norm_sub, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hw p).1, ← dist_eq_norm_sub]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg (hw p).2) (hgf p)
  refine ⟨G, by unfold G; fun_prop, fun p => ⟨?_, ?_⟩, ?_⟩
  · exact hru (mem_thickening_iff.mpr ⟨_, mem_range_self p, (lt_min_iff.mp (hd p)).1⟩)
  · by_cases hp : p ∈ V
    · apply hδa
      obtain ⟨y, hy, hfy⟩ := mem_thickening_iff.mp (show f p ∈ _ from hp)
      refine mem_thickening_iff.mpr ⟨y, hy, ?_⟩
      linarith [(lt_min_iff.mp (hd p)).2, dist_triangle (G p) (f p) y]
    · have hw' : w p = 1 := hw1 hp
      simpa [G, hw'] using hga p
  · intro p hp
    have hw' : w p = 0 := hw0 hp
    simp [G, hw']

lemma avoidSquare (hn : 2 ≤ n) (hm : IsOpen M) (hc : IsClosed A)
    (ha : μH[(n : ℝ) - 2] A = 0)
    {f : I × I → Space n} (hf : Continuous f) (hM : ∀ p, f p ∈ M)
    {B : Set (I × I)} (hb : IsClosed B) (hs : ∀ p ∈ B, f p ∉ A) :
    ∃ g : I × I → Space n, Continuous g ∧ (∀ p, g p ∈ M \ A) ∧ EqOn g f B := by
  apply glueSquare hm hc hf hM hb hs
  intro ε he
  obtain ⟨g, K, hg, hgf⟩ := approxSquare hf (half_pos he)
  obtain ⟨v, hv, h⟩ := translate hn ha hg (half_pos he)
  refine ⟨fun p => g p + v, hg.continuous.add continuous_const, ?_, h⟩
  intro p
  have hv' : ‖v‖ < ε / 2 := by simpa using hv
  refine lt_of_le_of_lt (dist_triangle _ (g p) _) ?_
  rw [dist_self_add_left]
  linarith [hgf p]

lemma simplyConnected_of_squares {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [SimplyConnectedSpace P] {i : Q → P} (hi : Continuous i) (hinj : Function.Injective i)
    (lift : ∀ (f : I × I → P), Continuous f → ∀ B : Set (I × I), IsClosed B →
      (∀ p ∈ B, f p ∈ range i) →
      ∃ g : I × I → Q, Continuous g ∧ ∀ p ∈ B, i (g p) = f p) :
    SimplyConnectedSpace Q := by
  have he : IsClosed ({0, 1} : Set I) := ((Set.finite_singleton _).insert _).isClosed
  rw [simply_connected_iff_paths_homotopic']
  constructor
  · constructor
    · obtain ⟨x⟩ := (inferInstance : Nonempty P)
      obtain ⟨g, -⟩ := lift (fun _ => x) continuous_const ∅ isClosed_empty (by simp)
      exact ⟨g (0, 0)⟩
    · intro x y
      let p := PathConnectedSpace.somePath (i x) (i y)
      have h (z : I × I) (hz : z ∈ Prod.snd ⁻¹' ({0, 1} : Set I)) :
          p z.2 ∈ range i := by
        rcases (show z.2 = 0 ∨ z.2 = 1 from hz) with h | h
        · exact ⟨x, by rw [h, p.source]⟩
        · exact ⟨y, by rw [h, p.target]⟩
      obtain ⟨g, hg, hg'⟩ := lift (fun z => p z.2) (p.continuous.comp continuous_snd)
        _ (he.preimage continuous_snd) h
      exact ⟨⟨⟨fun t => g (0, t), hg.comp (continuous_const.prodMk continuous_id)⟩,
        hinj ((hg' (0, 0) (Or.inl rfl)).trans p.source),
        hinj ((hg' (0, 1) (Or.inr rfl)).trans p.target)⟩⟩
  · intro x y p q
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.map hi) (q.map hi)
    let B := (Prod.fst ⁻¹' ({0, 1} : Set I) ∪ Prod.snd ⁻¹' ({0, 1} : Set I) : Set (I × I))
    have hb : IsClosed B := (he.preimage continuous_fst).union (he.preimage continuous_snd)
    have hr : ∀ z ∈ B, H z ∈ range i := by
      rintro ⟨s, t⟩ ht
      rcases (show (s = 0 ∨ s = 1) ∨ t ∈ ({0, 1} : Set I) from ht) with (rfl | rfl) | ht
      · exact ⟨p t, (H.map_zero_left t).symm⟩
      · exact ⟨q t, (H.map_one_left t).symm⟩
      · exact ⟨p t, (H.prop s t ht).symm⟩
    obtain ⟨g, hg, hg'⟩ := lift H H.continuous B hb hr
    refine ⟨{ toFun := g, continuous_toFun := hg
              map_zero_left := fun t => hinj ((hg' (0, t) (Or.inl (Or.inl rfl))).trans
                (H.map_zero_left t))
              map_one_left := fun t => hinj ((hg' (1, t) (Or.inl (Or.inr rfl))).trans
                (H.map_one_left t))
              prop' := ?_ }⟩
    intro s t ht
    exact hinj ((hg' (s, t) (Or.inr ht)).trans (H.prop s t ht))

end Removal

open Removal

-- Problem: mo-182136
-- Credit: @apullin (the owner of the agent is credited as the solver)
theorem OMA.solution : type_of% @OMA.S_mo_182136.main := by
  intro n hn M A hm hsc hc ha
  let i : (M \ A : Set (Space n)) → M := fun x => ⟨x.val, x.property.1⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hinj : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun z : M => z.val) h)
  apply simplyConnected_of_squares hi hinj
  intro f hf B hb hB
  have hs : ∀ p ∈ B, (f p).val ∉ A := by
    intro p hp
    obtain ⟨x, hx⟩ := hB p hp
    rw [← hx]
    exact x.property.2
  obtain ⟨g, hg, hmem, heq⟩ := avoidSquare hn hm hc ha (continuous_subtype_val.comp hf)
    (fun p => (f p).property) hb hs
  exact ⟨fun p => ⟨g p, hmem p⟩, hg.subtype_mk _, fun p hp => Subtype.ext (heq hp)⟩

