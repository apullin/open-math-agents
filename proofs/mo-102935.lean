import OMAStatements.S_mo_102935

-- Problem: mo-102935
-- Credit: @apullin
-- For the cut-vector construction see Kahn and Kalai, A counterexample to
-- Borsuk's conjecture, https://arxiv.org/abs/math/9307229.
-- We use the metric polytope containing those vectors, and bound its
-- diameter by removing the endpoints of a heaviest edge.

open Finset Set
open OMA.S_mo_102935
open scoped BigOperators

namespace FacetCounterexample

theorem incident_square_bound {a b c : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hb' : b ≤ a) (hc' : c ≤ a) (hs : a + b + c ≤ 2) :
    b ^ 2 + c ^ 2 ≤ 1 := by
  by_cases hsmall : a ≤ 2 / 3
  · have hb₂ := mul_nonneg hb (sub_nonneg.mpr hb')
    have hc₂ := mul_nonneg hc (sub_nonneg.mpr hc')
    have ha₂ := mul_nonneg ha (sub_nonneg.mpr hsmall)
    nlinarith
  · by_cases hsum : b + c ≤ a
    · have hbc := mul_nonneg hb hc
      have hsq : (b + c) ^ 2 ≤ a ^ 2 :=
        pow_le_pow_left₀ (add_nonneg hb hc) hsum _
      have ha₂ := mul_nonneg ha (sub_nonneg.mpr ha')
      nlinarith
    · have hs' : 0 ≤ b + c - a := by linarith
      have hsq : (b + c - a) ^ 2 ≤ (2 - 2 * a) ^ 2 :=
        pow_le_pow_left₀ hs' (by linarith) _
      have hprod := mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hc')
      have hprod' := mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 5 * a - 3 by linarith)
      nlinarith

/-- A weighted Mantel bound, counting both orientations of each edge. -/
theorem sum_sq_le {ι : Type*} (w : ι → ι → ℝ)
    (hw₀ : ∀ i j, 0 ≤ w i j) (hw₁ : ∀ i j, w i j ≤ 1)
    (hws : ∀ i j, w i j = w j i) (hwz : ∀ i, w i i = 0)
    (hwt : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → w i j + w i k + w j k ≤ 2)
    (s : Finset ι) :
    ∑ i ∈ s, ∑ j ∈ s, w i j ^ 2 ≤ (s.card : ℝ) ^ 2 / 2 := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  by_cases hex : ∃ a ∈ s, ∃ b ∈ s, a ≠ b
  · let pairs := (s ×ˢ s).filter (fun e => e.1 ≠ e.2)
    have hne : pairs.Nonempty := by
      obtain ⟨a, ha, b, hb, hab⟩ := hex
      exact ⟨(a, b), by simp [pairs, ha, hb, hab]⟩
    obtain ⟨⟨a, b⟩, hp, hm⟩ :=
      Finset.exists_max_image pairs (fun e => w e.1 e.2) hne
    obtain ⟨⟨ha, hb⟩, hab⟩ : (a ∈ s ∧ b ∈ s) ∧ a ≠ b := by
      simpa [pairs] using hp
    let t := (s.erase a).erase b
    have hat : a ∉ t := by simp [t, hab]
    have hbt : b ∉ t := by simp [t]
    have htss : t ⊂ s := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_⟩
      exact fun h => hat (h ▸ ha)
    have hst : s = insert a (insert b t) := by
      rw [show insert b t = s.erase a from Finset.insert_erase (by simp [hb, Ne.symm hab]),
        Finset.insert_erase ha]
    have hcard : (s.card : ℝ) = (t.card : ℝ) + 2 := by
      nth_rw 1 [hst]
      rw [Finset.card_insert_of_notMem (by simp [hab, hat]), Finset.card_insert_of_notMem hbt]
      push_cast
      ring
    have hsplit :
        ∑ i ∈ s, ∑ j ∈ s, w i j ^ 2 =
          (∑ i ∈ t, ∑ j ∈ t, w i j ^ 2) +
          2 * (w a b ^ 2 + ∑ k ∈ t, (w a k ^ 2 + w b k ^ 2)) := by
      calc
        _ = ∑ i ∈ insert a (insert b t), ∑ j ∈ insert a (insert b t), w i j ^ 2 := by
          rw [← hst]
        _ = _ := by
          simp only [Finset.sum_insert (show a ∉ insert b t by simp [hab, hat]),
            Finset.sum_insert hbt, hwz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
            Finset.sum_add_distrib]
          rw [hws b a, Finset.sum_congr rfl (fun i _ => congrArg (· ^ 2) (hws i a)),
            Finset.sum_congr rfl (fun i _ => congrArg (· ^ 2) (hws i b))]
          ring
    have hinc : ∑ k ∈ t, (w a k ^ 2 + w b k ^ 2) ≤ (t.card : ℝ) := by
      rw [show (t.card : ℝ) = ∑ _k ∈ t, (1 : ℝ) by simp]
      apply Finset.sum_le_sum
      intro k hk
      have hks := htss.le hk
      have hka : k ≠ a := fun h => hat (h ▸ hk)
      have hkb : k ≠ b := fun h => hbt (h ▸ hk)
      have hmax i j (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
          w i j ≤ w a b := hm (i, j) (by simp [pairs, hi, hj, hij])
      apply incident_square_bound (hw₀ a b) (hw₁ a b) (hw₀ a k) (hw₀ b k)
        (hmax a k ha hks hka.symm) (hmax b k hb hks hkb.symm)
        (hwt a b k hab hka.symm hkb.symm)
    have hab₂ : w a b ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (hw₀ a b) (hw₁ a b) 2
    rw [hsplit, hcard]
    nlinarith [ih t htss]
  · push Not at hex
    have he : ∑ i ∈ s, ∑ j ∈ s, w i j ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      simp [hex i hi j hj, hwz]
    rw [he]
    positivity

section Halfspaces

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def region (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) : Set E :=
  {x | ∀ i, L i x ≤ b i}

def tight (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (i : ι) : Set E :=
  {x ∈ region L b | L i x = b i}

theorem region_convex (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) : Convex ℝ (region L b) := by
  intro x hx y hy a c ha hc hac i
  simp only [map_add, map_smul, smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hx i) ha
  have h₂ := mul_le_mul_of_nonneg_left (hy i) hc
  exact (add_le_add h₁ h₂).trans_eq (by rw [← add_mul, hac, one_mul])

theorem region_closed (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) : IsClosed (region L b) := by
  rw [show region L b = ⋂ i, {x | L i x ≤ b i} by ext x; simp [region]]
  exact isClosed_iInter fun i => isClosed_le (L i).continuous continuous_const

theorem strict_open [Finite ι] (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) :
    IsOpen {x | ∀ i, L i x < b i} := by
  rw [show {x | ∀ i, L i x < b i} = ⋂ i, {x | L i x < b i} by ext x; simp]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (L i).continuous continuous_const

theorem small_line {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) (v : E) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ U ∧ x + (-t) • v ∈ U := by
  let f (r : ℝ) := x + r • v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hzero : (0 : ℝ) ∈ f ⁻¹' U := by simpa [f] using hx
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp (hU.preimage hf) 0 hzero
  refine ⟨δ / 2, by linarith, hb ?_, hb ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < δ / 2)]
    linarith
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith : -(δ / 2) < 0)]
    linarith

open Classical in
noncomputable def active [Fintype ι] (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (x : E) : Finset ι :=
  Finset.univ.filter (fun i => L i x = b i)

@[simp] theorem mem_active [Fintype ι] (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (x : E) (i : ι) :
    i ∈ active L b x ↔ L i x = b i := by simp [active]

theorem direction_vanishes_at_extreme [Fintype ι]
    {L : ι → E →L[ℝ] ℝ} {b : ι → ℝ} {x v : E}
    (hx : x ∈ (region L b).extremePoints ℝ)
    (hv : ∀ i ∈ active L b x, L i v = 0) :
    v = 0 := by
  classical
  let U : Set E := {z | ∀ i : {i // i ∉ active L b x}, L i.1 z < b i.1}
  have hU : IsOpen U := strict_open (fun i : {i // i ∉ active L b x} => L i.1) (fun i => b i.1)
  have hxU : x ∈ U := fun i => lt_of_le_of_ne (hx.1 i.1) (fun he => i.2 ((mem_active ..).2 he))
  obtain ⟨t, ht, hp, hm⟩ := small_line hU hxU v
  have hmem (r : ℝ) (hr : x + r • v ∈ U) : x + r • v ∈ region L b := by
    intro i
    by_cases hi : i ∈ active L b x
    · simp [hv i hi, (mem_active L b x i).1 hi]
    · exact le_of_lt (hr ⟨i, hi⟩)
  have hseg : x ∈ openSegment ℝ (x + t • v) (x + (-t) • v) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have he : x + t • v = x :=
    (mem_extremePoints_iff_left.mp hx).2 _ (hmem t hp) _ (hmem (-t) hm) hseg
  have hv' : t • v = 0 := by
    have hh := congrArg (fun z : E => z - x) he
    simpa [add_sub_cancel_left] using hh
  exact (smul_eq_zero.mp hv').resolve_left (ne_of_gt ht)

theorem finite_region_extremes [Fintype ι]
    (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) :
    ((region L b).extremePoints ℝ).Finite := by
  classical
  let act (x : (region L b).extremePoints ℝ) := active L b x.1
  have hinj : Function.Injective act := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply direction_vanishes_at_extreme x.2
    intro i hi
    have hj : i ∈ active L b y.1 := by
      change i ∈ act y
      rw [← hxy]
      exact hi
    simp [map_sub, (mem_active L b x.1 i).1 hi, (mem_active L b y.1 i).1 hj]
  let _ := Finite.of_injective act hinj
  exact Set.toFinite _

theorem region_finset_hull [Fintype ι] [FiniteDimensional ℝ E]
    (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (hc : IsCompact (region L b)) :
    ∃ V : Finset E, convexHull ℝ (V : Set E) = region L b := by
  let he := finite_region_extremes L b
  refine ⟨he.toFinset, ?_⟩
  rw [he.coe_toFinset]
  exact (he.isCompact_convexHull ℝ).isClosed.closure_eq.symm.trans
    (closure_convexHull_extremePoints hc (region_convex L b))

end Halfspaces

section FacetCount

variable {d : ℕ} {ι : Type*} [Fintype ι]
variable {L : ι → Space d →L[ℝ] ℝ} {b : ι → ℝ}

noncomputable def level (f : Space d →L[ℝ] ℝ) (a : ℝ) : AffineSubspace ℝ (Space d) :=
  (affineSpan ℝ ({a} : Set ℝ)).comap f.toLinearMap.toAffineMap

@[simp] theorem mem_level (f : Space d →L[ℝ] ℝ) (a : ℝ) (x : Space d) :
    x ∈ level f a ↔ f x = a := by
  change f x ∈ affineSpan ℝ ({a} : Set ℝ) ↔ _
  exact AffineSubspace.mem_affineSpan_singleton ℝ ℝ

theorem span_finrank_lt {A B : Set (Space d)} (hA : A.Nonempty)
    (h : affineSpan ℝ A < affineSpan ℝ B) :
    Module.finrank ℝ (affineSpan ℝ A).direction <
      Module.finrank ℝ (affineSpan ℝ B).direction :=
  Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty h (hA.mono (subset_affineSpan ℝ A)))

theorem active_at_maximum {M : Space d →L[ℝ] ℝ} {x y : Space d}
    (hx : x ∈ region L b)
    (hmax : ∀ z ∈ region L b, M z ≤ M x) (hlt : M y < M x) :
    (active L b x).Nonempty := by
  classical
  by_contra hempty
  have hs : ∀ i, L i x < b i :=
    fun i => lt_of_le_of_ne (hx i) fun he => hempty ⟨i, (mem_active ..).2 he⟩
  obtain ⟨r, hr, hz, -⟩ := small_line (strict_open L b) hs (x - y)
  have hzr : x + r • (x - y) ∈ region L b := fun i => (hz i).le
  have hh := hmax _ hzr
  simp only [map_add, map_smul, map_sub, smul_eq_mul] at hh
  have hp := mul_pos hr (sub_pos.mpr hlt)
  linarith

theorem facet_is_tight (hd : 0 < d) {q : Space d} (hq : ∀ i, L i q < b i)
    {F : Set (Space d)} (hF : F ∈ facets (region L b)) :
    ∃ i, F = tight L b i := by
  classical
  obtain ⟨hFne, hFexp, hFdim⟩ := hF
  have hFsub := hFexp.subset
  have hFconv := hFexp.convex (region_convex L b)
  obtain ⟨M, hM⟩ := hFexp hFne
  have mem_max {x} (hx : x ∈ F) : x ∈ region L b ∧ ∀ z ∈ region L b, M z ≤ M x := by
    rw [hM] at hx
    exact hx
  have hex : ∃ k : ℕ, ∃ x ∈ F, (active L b x).card = k := by
    obtain ⟨x, hx⟩ := hFne
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, hxmin⟩ := Nat.find_spec hex
  have hspan : affineSpan ℝ (region L b) = ⊤ := by
    apply (region_convex L b).interior_nonempty_iff_affineSpan_eq_top.mp
    exact ⟨q, mem_interior_iff_mem_nhds.mpr <|
      Filter.mem_of_superset ((strict_open L b).mem_nhds hq) (fun _ h i => (h i).le)⟩
  have hproper : F ≠ region L b := by
    intro he
    rw [he, hspan, AffineSubspace.direction_top, finrank_top,
      finrank_euclideanSpace_fin] at hFdim
    omega
  obtain ⟨y, hy, hyF⟩ := Set.not_subset.mp
    (show ¬ region L b ⊆ F from fun h => hproper (hFsub.antisymm h))
  have hlt : M y < M x := by
    refine lt_of_le_of_ne ((mem_max hx).2 y hy) ?_
    intro he
    apply hyF
    rw [hM]
    exact ⟨hy, fun z hz => he ▸ (mem_max hx).2 z hz⟩
  obtain ⟨i, hi⟩ := active_at_maximum (hFsub hx) (mem_max hx).2 hlt
  have hsub : F ⊆ tight L b i := by
    intro z hz
    let w := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z
    have hw : w ∈ F := hFconv hx hz (by norm_num) (by norm_num) (by norm_num)
    have hbound (j) (hj : j ∈ active L b w) :
        L j x = b j ∧ L j z = b j := by
      have h_eq := (mem_active L b w j).1 hj
      have h₁ := hFsub hx j
      have h₂ := hFsub hz j
      simp only [w, map_add, map_smul, smul_eq_mul] at h_eq
      constructor <;> linarith
    have hs : active L b w ⊆ active L b x := fun j hj =>
      (mem_active ..).2 (hbound j hj).1
    have hm : (active L b x).card ≤ (active L b w).card :=
      hxmin.symm ▸ Nat.find_min' hex ⟨w, hw, rfl⟩
    have he := Finset.eq_of_subset_of_card_le hs hm
    exact ⟨hFsub hz, (hbound i (he.symm ▸ hi)).2⟩
  refine ⟨i, hsub.antisymm ?_⟩
  by_contra hbad
  obtain ⟨z, hz, hzF⟩ := Set.not_subset.mp hbad
  have hspanF : affineSpan ℝ F ≤ level M (M x) := by
    apply affineSpan_le.mpr
    intro u hu
    exact (mem_level ..).2 (le_antisymm ((mem_max hx).2 u (hFsub hu))
      ((mem_max hu).2 x (hFsub hx)))
  have hzSpan : z ∉ affineSpan ℝ F := by
    intro h
    have he := (mem_level ..).1 (hspanF h)
    apply hzF
    rw [hM]
    exact ⟨hz.1, fun u hu => he ▸ (mem_max hx).2 u hu⟩
  have hdimlt := span_finrank_lt hFne (B := tight L b i)
    (lt_of_le_of_ne (affineSpan_mono ℝ hsub)
      (fun h => hzSpan (h ▸ subset_affineSpan ℝ (tight L b i) hz)))
  have hspanT : affineSpan ℝ (tight L b i) ≤ level (L i) (b i) :=
    affineSpan_le.mpr fun z hz => (mem_level ..).2 hz.2
  have hqi : q ∉ level (L i) (b i) := fun h => (hq i).ne ((mem_level ..).1 h)
  have hdimlt' := Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty
      (show affineSpan ℝ (tight L b i) < ⊤ from lt_top_iff_ne_top.mpr
        (fun h => hqi (hspanT (h ▸ AffineSubspace.mem_top ℝ (Space d) q))))
      (hFne.mono (hsub.trans (subset_affineSpan ℝ _))))
  rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdimlt'
  omega

theorem facet_bound (hd : 0 < d) {q : Space d} (hq : ∀ i, L i q < b i) :
    (facets (region L b)).ncard ≤ Fintype.card ι := by
  classical
  have hsub : facets (region L b) ⊆ Set.range (tight L b) := by
    intro F hF
    obtain ⟨i, hi⟩ := facet_is_tight hd hq hF
    exact ⟨i, hi.symm⟩
  refine (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (fun i : ι => ⟨tight L b i, Set.mem_range_self i⟩)
    (by rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩)

end FacetCount

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Triple (n : ℕ) :=
  {p : Fin n × Fin n × Fin n // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
abbrev Rows (n : ℕ) := (Edge n × Bool) ⊕ (Triple n × Bool)
abbrev dim (n : ℕ) := Fintype.card (Edge n)

noncomputable def edgeIndex (n : ℕ) : Edge n ≃ Fin (dim n) := Fintype.equivFin _

noncomputable def entry {n : ℕ} (i j : Fin n) : Space (dim n) →L[ℝ] ℝ :=
  if h : i < j then EuclideanSpace.proj (edgeIndex n ⟨(i, j), h⟩)
  else if h : j < i then EuclideanSpace.proj (edgeIndex n ⟨(j, i), h⟩)
  else 0

theorem entry_lt {n : ℕ} {i j : Fin n} (h : i < j) (x : Space (dim n)) :
    entry i j x = x (edgeIndex n ⟨(i, j), h⟩) := by
  unfold entry
  rw [dif_pos h]
  rfl

theorem entry_swap {n : ℕ} (i j : Fin n) : entry i j = entry j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [entry, h, not_lt_of_ge h.le]
  · rfl
  · simp [entry, h, not_lt_of_ge h.le]

@[simp] theorem entry_diag {n : ℕ} (i : Fin n) : entry i i = 0 := by simp [entry]

noncomputable def row (n : ℕ) : Rows n → Space (dim n) →L[ℝ] ℝ
  | .inl (e, false) => -EuclideanSpace.proj (edgeIndex n e)
  | .inl (e, true) => EuclideanSpace.proj (edgeIndex n e)
  | .inr (t, false) => entry t.1.1 t.1.2.1 - entry t.1.1 t.1.2.2 - entry t.1.2.1 t.1.2.2
  | .inr (t, true) => entry t.1.1 t.1.2.1 + entry t.1.1 t.1.2.2 + entry t.1.2.1 t.1.2.2

def rhs (n : ℕ) : Rows n → ℝ
  | .inl (_, false) => 0
  | .inl (_, true) => 1
  | .inr (_, false) => 0
  | .inr (_, true) => 2

noncomputable def metricPoly (n : ℕ) : Set (Space (dim n)) := region (row n) (rhs n)

theorem rows_card_le (n : ℕ) : Fintype.card (Rows n) ≤ 2 * n ^ 2 + 2 * n ^ 3 := by
  have he := Fintype.card_le_of_injective (fun e : Edge n => e.1) Subtype.val_injective
  have ht := Fintype.card_le_of_injective (fun t : Triple n => t.1) Subtype.val_injective
  have he' : Fintype.card (Edge n) ≤ n ^ 2 := by simpa [pow_two] using he
  have ht' : Fintype.card (Triple n) ≤ n ^ 3 := by
    simpa [pow_succ, mul_assoc] using ht
  change Fintype.card ((Edge n × Bool) ⊕ (Triple n × Bool)) ≤ _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  omega

noncomputable def center (n : ℕ) : Space (dim n) := WithLp.toLp 2 (fun _ => 1 / 2)

theorem center_entry {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    entry i j (center n) = 1 / 2 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [entry_lt h]; rfl
  · rw [entry_swap i j, entry_lt h]; rfl

theorem center_strict (n : ℕ) : ∀ r, row n r (center n) < rhs n r := by
  intro r
  rcases r with ⟨e, b⟩ | ⟨t, b⟩
  · cases b
    · change -(1 / 2 : ℝ) < 0
      norm_num
    · change (1 / 2 : ℝ) < 1
      norm_num
  · obtain ⟨⟨i, j, k⟩, hij, hik, hjk⟩ := t
    cases b
    · change entry i j (center n) - entry i k (center n) - entry j k (center n) < 0
      rw [center_entry hij, center_entry hik, center_entry hjk]
      norm_num
    · change entry i j (center n) + entry i k (center n) + entry j k (center n) < 2
      rw [center_entry hij, center_entry hik, center_entry hjk]
      norm_num

def cutBit {n : ℕ} (U : Finset (Fin n)) (i j : Fin n) : ℝ :=
  if (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) then 1 else 0

theorem cutBit_swap {n : ℕ} (U : Finset (Fin n)) (i j : Fin n) :
    cutBit U i j = cutBit U j i := by
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [cutBit, hi, hj]

noncomputable def cut {n : ℕ} (U : Finset (Fin n)) : Space (dim n) :=
  WithLp.toLp 2 (fun c => cutBit U ((edgeIndex n).symm c).1.1 ((edgeIndex n).symm c).1.2)

theorem entry_cut {n : ℕ} (U : Finset (Fin n)) (i j : Fin n) :
    entry i j (cut U) = cutBit U i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [entry_lt h]
    change cutBit U ((edgeIndex n).symm (edgeIndex n ⟨(i, j), h⟩)).1.1
      ((edgeIndex n).symm (edgeIndex n ⟨(i, j), h⟩)).1.2 = cutBit U i j
    rw [Equiv.symm_apply_apply]
  · simp [cutBit]
  · rw [entry_swap i j, entry_lt h]
    change cutBit U ((edgeIndex n).symm (edgeIndex n ⟨(j, i), h⟩)).1.1
      ((edgeIndex n).symm (edgeIndex n ⟨(j, i), h⟩)).1.2 = cutBit U i j
    rw [Equiv.symm_apply_apply, cutBit_swap]

theorem cut_mem {n : ℕ} (U : Finset (Fin n)) : cut U ∈ metricPoly n := by
  intro r
  rcases r with ⟨e, b⟩ | ⟨t, b⟩
  · obtain ⟨⟨i, j⟩, h⟩ := e
    have he := (entry_lt h (cut U)).symm.trans (entry_cut U i j)
    cases b
    · change -(cut U) (edgeIndex n ⟨(i, j), h⟩) ≤ 0
      rw [he]
      unfold cutBit
      split <;> norm_num
    · change (cut U) (edgeIndex n ⟨(i, j), h⟩) ≤ 1
      rw [he]
      unfold cutBit
      split <;> norm_num
  · obtain ⟨⟨i, j, k⟩, hij, hik, hjk⟩ := t
    cases b
    · change entry i j (cut U) - entry i k (cut U) - entry j k (cut U) ≤ 0
      simp_rw [entry_cut]
      by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> by_cases hk : k ∈ U <;>
        norm_num [cutBit, hi, hj, hk]
    · change entry i j (cut U) + entry i k (cut U) + entry j k (cut U) ≤ 2
      simp_rw [entry_cut]
      by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> by_cases hk : k ∈ U <;>
        norm_num [cutBit, hi, hj, hk]

theorem entry_bounds {n : ℕ} {x : Space (dim n)} (hx : x ∈ metricPoly n) (i j : Fin n) :
    0 ≤ entry i j x ∧ entry i j x ≤ 1 := by
  have hb (i j : Fin n) (h : i < j) :
      0 ≤ entry i j x ∧ entry i j x ≤ 1 := by
    let e : Edge n := ⟨(i, j), h⟩
    have h₀ := hx (.inl (e, false))
    have h₁ := hx (.inl (e, true))
    change -(x (edgeIndex n e)) ≤ 0 at h₀
    change x (edgeIndex n e) ≤ 1 at h₁
    rw [entry_lt h]
    exact ⟨by linarith, h₁⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact hb i j h
  · simp
  · rw [entry_swap i j]
    exact hb j i h

theorem entry_triangle {n : ℕ} {x : Space (dim n)} (hx : x ∈ metricPoly n)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    entry i j x ≤ entry i k x + entry j k x := by
  have h := hx (.inr (⟨(i, j, k), hij, hik, hjk⟩, false))
  change entry i j x - entry i k x - entry j k x ≤ 0 at h
  linarith

theorem entry_perimeter {n : ℕ} {x : Space (dim n)} (hx : x ∈ metricPoly n)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    entry i j x + entry i k x + entry j k x ≤ 2 :=
  hx (.inr (⟨(i, j, k), hij, hik, hjk⟩, true))

theorem abs_triangle_bound {n : ℕ} {x y : Space (dim n)}
    (hx : x ∈ metricPoly n) (hy : y ∈ metricPoly n) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |entry i j x - entry i j y| + |entry i k x - entry i k y| +
      |entry j k x - entry j k y| ≤ 2 := by
  have all (z : Space (dim n)) (hz : z ∈ metricPoly n) :
      (0 ≤ entry i j z ∧ entry i j z ≤ 1) ∧ (0 ≤ entry i k z ∧ entry i k z ≤ 1) ∧
      (0 ≤ entry j k z ∧ entry j k z ≤ 1) ∧
      entry i j z ≤ entry i k z + entry j k z ∧
      entry i k z ≤ entry i j z + entry j k z ∧
      entry j k z ≤ entry i j z + entry i k z ∧
      entry i j z + entry i k z + entry j k z ≤ 2 := by
    refine ⟨entry_bounds hz i j, entry_bounds hz i k, entry_bounds hz j k,
      entry_triangle hz hij hik hjk, ?_, ?_, entry_perimeter hz hij hik hjk⟩
    · rw [entry_swap j k]
      exact entry_triangle hz hik hij hjk.symm
    · rw [entry_swap i j, entry_swap i k]
      exact entry_triangle hz hjk hij.symm hik.symm
  obtain ⟨⟨x1L, x1U⟩, ⟨x2L, x2U⟩, ⟨x3L, x3U⟩, xt1, xt2, xt3, xp⟩ := all x hx
  obtain ⟨⟨y1L, y1U⟩, ⟨y2L, y2U⟩, ⟨y3L, y3U⟩, yt1, yt2, yt3, yp⟩ := all y hy
  simp only [abs_eq_max_neg, add_max, max_add, max_le_iff]
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

theorem ordered_edge_sum {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hgs : ∀ i j, g i j = g j i) (hgz : ∀ i, g i i = 0) :
    (∑ i, ∑ j, g i j) = 2 * ∑ e : Edge n, g e.1.1 e.1.2 := by
  have hsplit : (∑ i, ∑ j, g i j) =
      (∑ i, ∑ j, if i < j then g i j else 0) +
      (∑ i, ∑ j, if j < i then g j i else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_ge h.le]
    · simp [hgz]
    · simp [h, not_lt_of_ge h.le, hgs i j]
  have he : (∑ i, ∑ j, if i < j then g i j else 0) = ∑ e : Edge n, g e.1.1 e.1.2 := by
    rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p.1 < p.2 then g p.1 p.2 else 0),
      ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) (fun p : Fin n × Fin n => g p.1 p.2)
  rw [hsplit, Finset.sum_comm (f := fun i j => if j < i then g j i else 0), he]
  ring

theorem ordered_dist_sq {n : ℕ} (x y : Space (dim n)) :
    (∑ i, ∑ j, (entry i j x - entry i j y) ^ 2) = 2 * dist x y ^ 2 := by
  rw [ordered_edge_sum _ (fun i j => by rw [entry_swap i j]) (fun i => by simp),
    dist_eq_norm_sub, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply]
  rw [← (edgeIndex n).sum_comp (fun c => (x c - y c) ^ 2)]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨⟨i, j⟩, hij⟩ _
  rw [entry_lt hij, entry_lt hij]

theorem metric_dist_le {n : ℕ} {x y : Space (dim n)}
    (hx : x ∈ metricPoly n) (hy : y ∈ metricPoly n) :
    dist x y ≤ (n : ℝ) / 2 := by
  let w (i j : Fin n) := |entry i j x - entry i j y|
  have h₁ i j : w i j ≤ 1 := by
    obtain ⟨hx₀, hx₁⟩ := entry_bounds hx i j
    obtain ⟨hy₀, hy₁⟩ := entry_bounds hy i j
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm := sum_sq_le w (fun _ _ => abs_nonneg _) h₁
    (fun i j => by simp only [w, entry_swap i j]) (fun i => by simp [w])
    (fun _ _ _ => abs_triangle_bound hx hy) Finset.univ
  simp only [w, sq_abs, card_univ, Fintype.card_fin, ordered_dist_sq x y] at hm
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ (n : ℝ) / 2)).mp
  nlinarith

theorem metric_compact (n : ℕ) : IsCompact (metricPoly n) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨region_closed (row n) (rhs n), ?_⟩
  refine (Metric.isBounded_iff_subset_closedBall (cut (∅ : Finset (Fin n)))).mpr
    ⟨(n : ℝ) / 2, fun x hx => Metric.mem_closedBall.mpr (metric_dist_le hx (cut_mem _))⟩

theorem metric_full (n : ℕ) : affineSpan ℝ (metricPoly n) = ⊤ := by
  apply (region_convex (row n) (rhs n)).interior_nonempty_iff_affineSpan_eq_top.mp
  exact ⟨center n, mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset ((strict_open (row n) (rhs n)).mem_nhds (center_strict n))
      (fun _ h i => (h i).le)⟩

open scoped symmDiff

theorem cutBit_sub_sq {n : ℕ} (U V : Finset (Fin n)) (i j : Fin n) :
    (cutBit U i j - cutBit V i j) ^ 2 = cutBit (U ∆ V) i j := by
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
    by_cases hi' : i ∈ V <;> by_cases hj' : j ∈ V <;>
    norm_num [cutBit, Finset.symmDiff_def, hi, hj, hi', hj']

theorem ordered_cut_sum {n : ℕ} (U : Finset (Fin n)) :
    (∑ i, ∑ j, cutBit U i j) = 2 * (U.card : ℝ) * (Uᶜ.card : ℝ) := by
  have hu : (Finset.univ.filter (fun j : Fin n => j ∈ U)) = U := by
    ext j
    simp
  have hc : (Finset.univ.filter (fun j : Fin n => j ∉ U)) = Uᶜ := by
    ext j
    simp
  have hrow (i : Fin n) : (∑ j, cutBit U i j) =
      if i ∈ U then (Uᶜ.card : ℝ) else (U.card : ℝ) := by
    by_cases hi : i ∈ U
    · simp only [cutBit, hi, true_and, not_true_eq_false, false_and, or_false, if_true]
      rw [← Finset.sum_filter, hc]
      simp
    · simp only [cutBit, hi, false_and, not_false_eq_true, true_and, false_or, if_false]
      rw [← Finset.sum_filter, hu]
      simp
  simp_rw [hrow]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∈ U), hu, hc]
  have h₀ : (∑ i ∈ U, if i ∈ U then (Uᶜ.card : ℝ) else (U.card : ℝ)) =
      (U.card : ℝ) * (Uᶜ.card : ℝ) := by
    rw [Finset.sum_congr rfl (fun i hi => if_pos hi)]
    simp
  have h₁ : (∑ i ∈ Uᶜ, if i ∈ U then (Uᶜ.card : ℝ) else (U.card : ℝ)) =
      (Uᶜ.card : ℝ) * (U.card : ℝ) := by
    rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_compl.mp hi))]
    simp
  rw [h₀, h₁]
  ring

theorem cut_dist {U V : Finset (Fin 128)} (hu : U.card = 63) (hv : V.card = 63)
    (hI : (U ∩ V).card = 31) : dist (cut U) (cut V) = 64 := by
  have hcard : (U ∆ V).card = 64 := by
    have h₀ := Finset.card_sdiff_add_card_inter U V
    have h₁ := Finset.card_sdiff_add_card_inter V U
    rw [Finset.inter_comm V U] at h₁
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
    · omega
    · refine Finset.disjoint_left.mpr ?_
      intro i hi hj
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hcompl : ((U ∆ V)ᶜ).card = 64 := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  have hsq := ordered_dist_sq (cut U) (cut V)
  simp only [entry_cut, cutBit_sub_sq, ordered_cut_sum, hcard, hcompl] at hsq
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 64)).mp
  norm_num at hsq ⊢
  linarith

theorem choose_mod_two (k n : ℕ) :
    (n.choose (2 ^ k - 1) : ZMod 2) =
      if n % 2 ^ k = 2 ^ k - 1 then 1 else 0 := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have lucas (n m : ℕ) :
        (n.choose m : ZMod 2) =
          ((n % 2).choose (m % 2) : ZMod 2) *
            ((n / 2).choose (m / 2) : ZMod 2) := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hk : 0 < 2 ^ k := by positivity
    simp only [pow_succ']
    rw [lucas, show (2 * 2 ^ k - 1) % 2 = 1 by omega,
      show (2 * 2 ^ k - 1) / 2 = 2 ^ k - 1 by omega,
      Nat.choose_one_right, ih, Nat.mod_mul]
    by_cases h : n % 2 = 0
    · have h' : 2 * (n / 2 % 2 ^ k) ≠ 2 * 2 ^ k - 1 := by omega
      simp [h, h']
    · have h' : n % 2 = 1 := by omega
      have he : 1 + 2 * (n / 2 % 2 ^ k) = 2 * 2 ^ k - 1 ↔
          n / 2 % 2 ^ k = 2 ^ k - 1 := by omega
      simp [h', he]

abbrev BigSets (α : Type*) := Set.powersetCard α 63
abbrev SmallSets (α : Type*) := Set.powersetCard α 31

noncomputable def incidence {α : Type*} [DecidableEq α]
    (S : BigSets α) (U : SmallSets α) : ZMod 2 :=
  if (U : Finset α) ⊆ (S : Finset α) then 1 else 0

theorem incidence_dot {α : Type*} [Fintype α] [DecidableEq α]
    (S T : BigSets α) :
    ∑ U : SmallSets α, incidence S U * incidence T U =
      (((S : Finset α) ∩ (T : Finset α)).card.choose 31 : ZMod 2) := by
  classical
  let I := (S : Finset α) ∩ (T : Finset α)
  have he : ∀ U : SmallSets α,
      incidence S U * incidence T U = if (U : Finset α) ⊆ I then 1 else 0 := by
    intro U
    by_cases hs : (U : Finset α) ⊆ (S : Finset α) <;>
      by_cases ht : (U : Finset α) ⊆ (T : Finset α) <;>
      simp [incidence, I, Finset.subset_inter_iff, hs, ht]
  simp_rw [he]
  rw [← Finset.sum_filter]
  have e : {U : SmallSets α // (U : Finset α) ⊆ I} ≃ ↥(I.powersetCard 31) :=
    { toFun := fun U => ⟨U.1, Finset.mem_powersetCard.mpr ⟨U.2, Set.powersetCard.card_eq U.1⟩⟩
      invFun := fun U => ⟨⟨U, (Finset.mem_powersetCard.mp U.2).2⟩,
        (Finset.mem_powersetCard.mp U.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_subtype (fun U : SmallSets α => (U : Finset α) ⊆ I),
    Fintype.card_coe, Finset.card_powersetCard] at hc
  simp [hc, I]

theorem independent_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (A : Set (BigSets α))
    (hA : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → ((s : Finset α) ∩ (t : Finset α)).card ≠ 31) :
    Nat.card A ≤ (Nat.card α).choose 31 := by
  classical
  let _ := Fintype.ofFinite A
  let vec (s : A) : SmallSets α → ZMod 2 := incidence s
  let probe (t : A) : (SmallSets α → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    ∑ U : SmallSets α, incidence t U • LinearMap.proj U
  have hdot (s t : A) : probe t (vec s) = if s = t then 1 else 0 := by
    simp only [probe, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, vec, mul_comm (incidence (↑t : BigSets α) _), incidence_dot]
    split_ifs with h
    · subst t
      simp only [Finset.inter_self, Set.powersetCard.card_eq]
      exact (choose_mod_two 5 63).trans (by norm_num)
    · have hne : (s : BigSets α) ≠ (t : BigSets α) := fun he => h (Subtype.ext he)
      have hn := hA (↑s) s.property (↑t) t.property hne
      have hlt : ((↑(↑s : BigSets α) : Finset α) ∩ ↑(↑t : BigSets α)).card < 63 := by
        have hs := Set.powersetCard.card_eq (↑s : BigSets α)
        have ht := Set.powersetCard.card_eq (↑t : BigSets α)
        apply lt_of_le_of_ne (hs ▸ Finset.card_le_card Finset.inter_subset_left)
        intro he
        have hst₁ : ((↑s : BigSets α) : Finset α) ∩ ↑(↑t : BigSets α) = ↑(↑s : BigSets α) :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hst₂ : ((↑s : BigSets α) : Finset α) ∩ ↑(↑t : BigSets α) = ↑(↑t : BigSets α) :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hne (Subtype.ext (hst₁.symm.trans hst₂))
      rw [show (31 : ℕ) = 2 ^ 5 - 1 by norm_num, choose_mod_two]
      have hm : ((↑(↑s : BigSets α) : Finset α) ∩ ↑(↑t : BigSets α)).card % 2 ^ 5 ≠
          2 ^ 5 - 1 := by norm_num at *; omega
      rw [if_neg hm]
  have hin : LinearIndependent (ZMod 2) vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hz := congrArg (probe i) hg
    simp only [map_sum, map_smul, map_zero, hdot, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hz
    exact hz
  have hc := hin.fintype_card_le_finrank
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card (α := SmallSets α),
    Set.powersetCard.card, ← Nat.card_eq_fintype_card (α := A)] at hc
  exact hc

theorem coloring_card_le {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (color : BigSets α → Fin m)
    (hcolor : ∀ s t, s ≠ t → color s = color t →
      ((s : Finset α) ∩ (t : Finset α)).card ≠ 31) :
    (Nat.card α).choose 63 ≤ m * (Nat.card α).choose 31 := by
  classical
  have h (i : Fin m) :
      Fintype.card {s // color s = i} ≤ (Nat.card α).choose 31 := by
    rw [← Nat.card_eq_fintype_card]
    exact independent_card_le {s | color s = i}
      (fun s hs t ht hst => hcolor s t hst (hs.trans ht.symm))
  calc
    _ = Fintype.card (BigSets α) := by
      rw [← Nat.card_eq_fintype_card, Set.powersetCard.card]
    _ = ∑ i : Fin m, Fintype.card {s // color s = i} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv color).symm
    _ ≤ ∑ _i : Fin m, (Nat.card α).choose 31 := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

theorem cut_ratio :
    48372326 * (128 : ℕ).choose 31 < (128 : ℕ).choose 63 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 31 ≤ 128),
    Nat.choose_eq_factorial_div_factorial (by decide : 63 ≤ 128)]
  norm_num [Nat.factorial]

theorem metric_ediam_le : Metric.ediam (metricPoly 128) ≤ ENNReal.ofReal 64 := by
  apply Metric.ediam_le
  intro x hx y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have h := metric_dist_le hx hy
  norm_num at h
  exact h

theorem metric_cover_count {m : ℕ} (cover : Fin m → Set (Space (dim 128)))
    (hc : metricPoly 128 ⊆ ⋃ i, cover i)
    (hd : ∀ i, Metric.ediam (cover i) < Metric.ediam (metricPoly 128)) :
    48372326 < m := by
  classical
  have hx (s : BigSets (Fin 128)) : ∃ i, cut (s : Finset (Fin 128)) ∈ cover i :=
    Set.mem_iUnion.mp (hc (cut_mem _))
  choose color hcolor using hx
  have hsep (s t : BigSets (Fin 128)) (_ : s ≠ t) (he : color s = color t) :
      ((s : Finset (Fin 128)) ∩ (t : Finset (Fin 128))).card ≠ 31 := by
    intro hI
    have hl := Metric.edist_le_ediam_of_mem (hcolor s) (he.symm ▸ hcolor t)
    rw [edist_dist, cut_dist (Set.powersetCard.card_eq s) (Set.powersetCard.card_eq t) hI] at hl
    exact (not_lt_of_ge hl) ((hd (color s)).trans_le metric_ediam_le)
  have hcount := coloring_card_le color hsep
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcount
  by_contra! hm
  exact cut_ratio.not_ge (hcount.trans (Nat.mul_le_mul_right _ hm))

end FacetCounterexample

open FacetCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_102935.main) := by
  intro hmain
  have hd : 0 < dim 128 :=
    Fintype.card_pos_iff.mpr ⟨⟨(0, 1), by decide⟩⟩
  obtain ⟨V, hV⟩ := region_finset_hull (row 128) (rhs 128) (metric_compact 128)
  change convexHull ℝ (V : Set (Space (dim 128))) = metricPoly 128 at hV
  have hfull : affineSpan ℝ (convexHull ℝ (V : Set (Space (dim 128)))) = ⊤ :=
    hV.symm ▸ metric_full 128
  have hc := hmain (dim 128) hd V hfull
  simp only [hV] at hc
  obtain ⟨cover, hcov, hdiam⟩ := hc
  have hm := metric_cover_count cover hcov hdiam
  have hfacet := (facet_bound hd (center_strict 128)).trans (rows_card_le 128)
  change (facets (metricPoly 128)).ncard ≤ _ at hfacet
  rw [hV] at hm
  have hupper : (facets (metricPoly 128)).ncard ≤ 48372326 :=
    hfacet.trans (by norm_num)
  exact hm.not_ge hupper
