import OMAStatements.S_mo_97747
import Mathlib

-- Problem: mo-97747
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_97747 Set Metric Topology Filter
open scoped NNReal
namespace TwoPoles

variable {M E : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- A displacement with Lipschitz constant at most one half.
lemma bump (p v : E) {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) :
    ∃ H : E ≃ₜ E, (∀ y, r ≤ dist y p → H y = y) ∧
      ∀ y, dist y p < r → ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ H y = y - t • v := by
  let d := 2 * (‖v‖ + 1)
  have hd : 0 < d := by unfold d; positivity
  let t (y : E) := max (r - dist y p) 0 / d
  let g (y : E) := y - t y • v
  let L := ContinuousLinearEquiv.refl ℝ E
  have hg : ApproximatesLinearOn g (L : E →L[ℝ] E) univ (1/2) := by
    intro x _ y _
    change ‖x - t x • v - (y - t y • v) - (x - y)‖ ≤ _
    rw [show x - t x • v - (y - t y • v) - (x - y) = (t y - t x) • v by
      rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs]
    have h : |t y - t x| ≤ ‖x - y‖ / d := by
      unfold t
      rw [← sub_div, abs_div, abs_of_pos hd]
      apply div_le_div_of_nonneg_right _ hd.le
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show r - dist y p - (r - dist x p) = dist x p - dist y p by ring]
      simpa [dist_eq_norm] using abs_dist_sub_le x y p
    refine (mul_le_mul_of_nonneg_right h (norm_nonneg v)).trans ?_
    norm_num
    field_simp
    unfold d
    nlinarith [norm_nonneg (x - y)]
  have hL : Subsingleton E ∨ (1/2 : ℝ≥0) < ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ := by
    cases subsingleton_or_nontrivial E with
    | inl h => exact Or.inl h
    | inr h =>
      right
      change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      rw [ContinuousLinearMap.nnnorm_id]
      norm_num
  refine ⟨hg.toHomeomorph g hL, ?_, ?_⟩
  · intro y hy
    change g y = y
    simp [g, t, max_eq_right (sub_nonpos.mpr hy)]
  · intro y hy
    refine ⟨t y, div_pos (lt_max_of_lt_left (sub_pos.mpr hy)) hd, ?_, rfl⟩
    apply (div_le_iff₀ hd).mpr
    unfold d
    exact max_le (by linarith [dist_nonneg (x := y) (y := p), norm_nonneg v]) (by positivity)

-- Combine the local decreases. Equality of heights forces a move to fix the point.
lemma descend {f : M → ℝ} (hf : Continuous f) {a b : ℝ} {S : Set M}
    (hc : IsCompact {x | a ≤ f x ∧ f x ≤ b})
    (step : ∀ x, a ≤ f x → f x ≤ b → ∃ H : M ≃ₜ M, EqOn H id S ∧
      (∀ y, H y = y ∨ f (H y) < f y) ∧ f (H x) < f x) :
    ∃ H : M ≃ₜ M, EqOn H id S ∧ ∀ x, f x ≤ b → f (H x) < a := by
  let P (T : Set M) := ∃ H : M ≃ₜ M, EqOn H id S ∧
      (∀ y, H y = y ∨ f (H y) < f y) ∧ ∀ y ∈ T, f (H y) < f y
  have h : P {x | a ≤ f x ∧ f x ≤ b} := by
    apply hc.induction_on (p := P)
    · exact ⟨.refl M, fun _ _ => rfl, fun _ => .inl rfl, by simp⟩
    · rintro s t hst ⟨H, hS, hd, ht⟩
      exact ⟨H, hS, hd, fun y hy => ht y (hst hy)⟩
    · rintro s t ⟨H, hS, hd, hs⟩ ⟨G, gS, gd, ht⟩
      refine ⟨H.trans G, fun y hy => ?_, fun y => ?_, fun y hy => ?_⟩
      · rw [Homeomorph.trans_apply, hS hy]
        exact gS hy
      · rw [Homeomorph.trans_apply]
        rcases hd y with e | e
        · rw [e]; exact gd y
        · right
          rcases gd (H y) with g | g
          · rwa [g]
          · exact g.trans e
      · rw [Homeomorph.trans_apply]
        rcases hy with hy | hy
        · rcases gd (H y) with g | g
          · rw [g]; exact hs y hy
          · exact g.trans (hs y hy)
        · rcases hd y with e | e
          · rw [e]; exact ht y hy
          · rcases gd (H y) with g | g
            · rwa [g]
            · exact g.trans e
    · intro x hx
      obtain ⟨H, hS, hd, ht⟩ := step x hx.1 hx.2
      exact ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_lt (hf.comp H.continuous) hf).mem_nhds ht),
        H, hS, hd, fun _ hy => hy⟩
  obtain ⟨H, hS, hd, ht⟩ := h
  have hle (x) : f (H x) ≤ f x := by
    rcases hd x with e | e
    · exact le_of_eq (congrArg f e)
    · exact e.le
  obtain ⟨d, hd0, hd⟩ := hc.exists_forall_le'
    (hf.sub (hf.comp H.continuous)).continuousOn
    (a := 0) (fun x hx => sub_pos.mpr (ht x hx))
  have iter (n : ℕ) : ∃ G : M ≃ₜ M, EqOn G id S ∧
      ∀ x, f x ≤ b → f (G x) < a ∨ f (G x) ≤ b - n*d := by
    induction n with
    | zero => exact ⟨.refl M, fun _ _ => rfl, fun x hx => .inr (by simpa)⟩
    | succ n ih =>
      obtain ⟨G, gS, hg⟩ := ih
      refine ⟨G.trans H, fun x hx => ?_, fun x hx => ?_⟩
      · rw [Homeomorph.trans_apply, gS hx]; exact hS hx
      rw [Homeomorph.trans_apply]
      rcases lt_or_ge (f (G x)) a with h | h
      · exact .inl ((hle _).trans_lt h)
      have hb := (hg x hx).resolve_left (not_lt.mpr h)
      have hu := hd (G x) ⟨h, hb.trans (sub_le_self _ (by positivity))⟩
      change d ≤ f (G x) - f (H (G x)) at hu
      right
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/d)
  obtain ⟨G, gS, hg⟩ := iter n
  refine ⟨G, gS, fun x hx => (hg x hx).elim id fun h => ?_⟩
  linarith [(div_lt_iff₀ hd0).mp hn]

variable [CompactSpace M]

lemma liftMove (e : OpenPartialHomeomorph E M) (H : E ≃ₜ E) {K : Set E}
    (hc : IsCompact K) (hs : K ⊆ e.source) (hf : ∀ x, x ∉ K → H x = x) :
    ∃ G : M ≃ₜ M, (∀ x ∈ e.source, G (e x) = e (H x)) ∧
      ∀ y, y ∉ e '' K → G y = y := by
  classical
  let G (y : M) := if y ∈ e.target then e (H (e.symm y)) else y
  have hm (x : E) (hx : x ∈ e.source) : H x ∈ e.source := by
    by_contra h
    exact h ((H.injective (hf _ (mt (@hs _) h))).symm ▸ hx)
  have he (x : E) (hx : x ∈ e.source) : G (e x) = e (H x) := by
    simp [G, e.map_source hx, e.left_inv hx]
  have ho (y) (hy : y ∉ e '' K) : G y = y := by
    unfold G
    split_ifs with h
    · rw [hf, e.right_inv h]
      exact fun hk => hy ⟨_, hk, e.right_inv h⟩
    · rfl
  have hiff (y) : G y ∈ e.target ↔ y ∈ e.target := by
    unfold G
    split_ifs with hy
    · exact iff_of_true (e.map_source (hm _ (e.map_target hy))) hy
    · rfl
  have hb : Function.Bijective G := by
    constructor
    · intro y z h
      by_cases hy : y ∈ e.target
      · have hz := (hiff z).mp (h ▸ (hiff y).mpr hy)
        simp only [G, if_pos hy, if_pos hz] at h
        exact e.symm.injOn hy hz
          (H.injective (e.injOn (hm _ (e.map_target hy)) (hm _ (e.map_target hz)) h))
      · have hz : z ∉ e.target := fun hz => hy ((hiff y).mp (h.symm ▸ (hiff z).mpr hz))
        simpa [G, hy, hz] using h
    · intro y
      by_cases hy : y ∈ e.target
      · obtain ⟨x, hx⟩ := H.surjective (e.symm y)
        have hx' : x ∈ e.source := by
          by_contra hn
          rw [hf _ (mt (@hs _) hn)] at hx
          exact hn (hx.symm ▸ e.map_target hy)
        exact ⟨e x, by rw [he x hx', hx, e.right_inv hy]⟩
      · exact ⟨y, by simp [G, hy]⟩
  have hcont : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ e.target
    · apply ((e.continuousAt (hm _ (e.map_target hy))).comp (f := (H ∘ e.symm))
        (H.continuous.continuousAt.comp (e.continuousAt_symm hy))).congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      exact if_pos hz
    · have h : y ∉ e '' K := by
        rintro ⟨x, hx, rfl⟩
        exact hy (e.map_source (hs hx))
      apply continuousAt_id.congr_of_eventuallyEq
      filter_upwards [(hc.image_of_continuousOn (e.continuousOn.mono hs)).isClosed.isOpen_compl.mem_nhds h] with z hz
      exact ho z hz
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hb) hcont, he, ho⟩

lemma lower {n : ℕ} {x : M} {f : M → ℝ}
    (hx : TopologicallyRegularAt (n := n) f x) {S : Set M}
    (hs : IsClosed S) (hxs : x ∉ S) :
    ∃ H : M ≃ₜ M, EqOn H id S ∧
      (∀ y, H y = y ∨ f (H y) < f y) ∧ f (H x) < f x := by
  obtain ⟨e, he, i, hf⟩ := hx
  have hU : e.target ∩ e.symm ⁻¹' Sᶜ ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source he))
      ((e.continuousAt_symm (e.map_source he)).preimage_mem_nhds
        (hs.isOpen_compl.mem_nhds (by rwa [e.left_inv he])))
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hU
  let s := min r 1
  have hpos : 0 < s := lt_min hr one_pos
  have hk : closedBall (e x) s ⊆ e.target ∩ e.symm ⁻¹' Sᶜ :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hsub
  obtain ⟨H, ho, hi⟩ := bump (e x) (EuclideanSpace.single i 1) hpos (min_le_right _ _)
  obtain ⟨G, hg, hout⟩ := liftMove e.symm H (isCompact_closedBall (e x) s)
    (hk.trans inter_subset_left) (fun y hy => ho y (le_of_not_ge hy))
  have inside (z) (hz : dist z (e x) < s) : f (G (e.symm z)) < f (e.symm z) := by
    have ht := (hk (mem_closedBall.mpr hz.le)).1
    have ht' : H z ∈ e.target := by
      by_contra hn
      have h := ho (H z) (le_of_not_gt fun a => hn (hk (mem_closedBall.mpr a.le)).1)
      exact hn ((H.injective h).symm ▸ ht)
    rw [hg _ ht, hf _ (e.map_target ht'), hf _ (e.map_target ht),
      e.right_inv ht', e.right_inv ht]
    obtain ⟨t, ht0, _, heq⟩ := hi z hz
    simp [heq, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single_apply, ht0]
  refine ⟨G, fun y hy => hout y ?_, fun y => ?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact (hk hz).2 hy
  · by_cases h : y ∈ e.symm '' closedBall (e x) s
    · obtain ⟨z, hz, rfl⟩ := h
      rcases lt_or_ge (dist z (e x)) s with h | h
      · exact Or.inr (inside z h)
      · left
        rw [hg _ (hk hz).1, ho z h]
    · exact Or.inl (hout y h)
  · simpa only [e.left_inv he] using inside (e x) (by simpa)

-- The same descent argument in the model, with norm in place of height.
lemma shrink {a b : ℝ} (ha : 0 < a) :
    ∃ H : E ≃ₜ E, EqOn H id (closedBall 0 (b+1))ᶜ ∧
      ∀ x, ‖x‖ ≤ b → ‖H x‖ < a := by
  apply descend continuous_norm
  · have h : {x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} =
        closedBall 0 b ∩ {x | a ≤ ‖x‖} := by
      ext; simp [and_comm]
    rw [h]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  intro x hx hb
  let r := min (a/3) 1
  have hr : 0 < r := lt_min (by positivity) one_pos
  obtain ⟨H, ho, hi⟩ := bump x x hr (min_le_right _ _)
  have hlt (y) (hy : dist y x < r) : ‖H y‖ < ‖y‖ := by
    obtain ⟨t, ht, ht1, he⟩ := hi y hy
    have hxy : ‖y-x‖ < ‖y‖ := by
      rw [← dist_eq_norm]
      have h := dist_triangle x y 0
      rw [dist_zero_right, dist_zero_right, dist_comm x y] at h
      linarith [show r ≤ a/3 from min_le_left _ _]
    rw [he, show y - t • x = (1-t) • y + t • (y-x) by module]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_pos ht]
    nlinarith
  refine ⟨H, fun y hy => ho y ?_, fun y => ?_, hlt x (by simpa)⟩
  · change ¬dist y 0 ≤ b+1 at hy
    have h := dist_triangle y x 0
    rw [dist_zero_right x] at h
    linarith [show r ≤ 1 from min_le_right _ _]
  · exact (le_or_gt r (dist y x)).imp (ho y) (hlt y)

lemma compress {n : ℕ} {f : M → ℝ} (hf : Continuous f) {p q : M}
    (hp : ∀ y, y ≠ p → f p < f y) (hq : ∀ y, y ≠ q → f y < f q)
    (reg : ∀ x, x ≠ p → x ≠ q → TopologicallyRegularAt (n := n) f x)
    {U : Set M} (hu : IsOpen U) (hpu : p ∈ U) :
    ∃ V ∈ 𝓝 p, ∀ K : Set M, IsCompact K → q ∉ K →
      ∃ D : M ≃ₜ M, EqOn D id V ∧ D q = q ∧ MapsTo D K U := by
  obtain ⟨a, ha, hU⟩ := hu.isClosed_compl.isCompact.exists_forall_le' hf.continuousOn
    (a := f p) (fun y hy => hp y (by rintro rfl; exact hy hpu))
  obtain ⟨c, hc, hca⟩ := exists_between ha
  refine ⟨{y | f y ≤ c}, mem_of_superset ((isOpen_lt hf continuous_const).mem_nhds hc)
    (fun y h => show f y ≤ c from le_of_lt (show f y < c from h)), fun K hK hqK => ?_⟩
  obtain ⟨d, hd, hK'⟩ := hK.exists_forall_le' hf.neg.continuousOn
    (a := -f q) (fun y hy => neg_lt_neg (hq y (by rintro rfl; exact hqK hy)))
  let S := {y | f y ≤ c} ∪ {q}
  have hs : IsClosed S := (isClosed_le hf continuous_const).union isClosed_singleton
  have hb : -d < f q := by linarith
  obtain ⟨D, hD, hpush⟩ := descend hf (S := S) (a := a) (b := -d)
    ((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const)).isCompact
    (by
      intro x hx hx'
      have hxp : x ≠ p := by rintro rfl; exact ha.not_ge hx
      have hxq : x ≠ q := by rintro rfl; exact hb.not_ge hx'
      exact lower (reg x hxp hxq) hs
        (fun h => h.elim (fun h => (hca.trans_le hx).not_ge h) hxq))
  refine ⟨D, fun _ h => hD (.inl h), hD (.inr rfl), fun x hx => ?_⟩
  by_contra hy
  exact (hpush x (by have h : d ≤ -f x := hK' x hx; linarith)).not_ge (hU _ hy)


-- Conjugate compression by a shrink in the chart to keep an arbitrary compact T fixed.
lemma improve (e : OpenPartialHomeomorph E M) (hs : ∀ x, x ∈ e.source)
    {q : M} (hq : q ∉ e.target) {V : Set M} (hv : V ∈ 𝓝 (e 0))
    (move : ∀ K : Set M, IsCompact K → q ∉ K →
      ∃ D : M ≃ₜ M, EqOn D id V ∧ D q = q ∧ MapsTo D K e.target)
    {T K : Set M} (ht : IsCompact T) (hu : T ⊆ e.target)
    (hk : IsCompact K) (hqk : q ∉ K) :
    ∃ H : M ≃ₜ M, H q = q ∧ MapsTo H K e.target ∧ EqOn H id T := by
  obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.mp
    ((e.continuousAt (hs 0)).preimage_mem_nhds hv)
  obtain ⟨b, hb⟩ := ht.exists_bound_of_continuousOn (e.symm.continuousOn.mono hu)
  obtain ⟨L, hl, hsh⟩ := shrink (E := E) (b := b) ha
  obtain ⟨G, hg, hout⟩ := liftMove e L (isCompact_closedBall 0 (b+1)) (fun x _ => hs x)
    (fun x hx => hl hx)
  have outside (x) (hx : x ∉ e.target) : G x = x := by
    apply hout
    rintro ⟨z, _, rfl⟩
    exact hx (e.map_source (hs z))
  have gq := outside q hq
  obtain ⟨D, hd, dq, hdk⟩ := move (G '' K) (hk.image G.continuous) (by
    rintro ⟨x, hx, h⟩
    exact hqk (G.injective (h.trans gq.symm) ▸ hx))
  refine ⟨(G.trans D).trans G.symm, by simp only [Homeomorph.trans_apply, gq, dq]; exact (G.symm_apply_eq.mpr gq.symm), fun x hx => ?_, fun x hx => ?_⟩
  · have h := hdk (mem_image_of_mem G hx)
    change G.symm (D (G x)) ∈ e.target
    by_contra hn
    have eq := outside _ hn
    rw [G.apply_symm_apply] at eq
    exact hn (eq ▸ h)
  · have gmem : G x ∈ V := by
      have eq := hg (e.symm x) (hs _)
      rw [e.right_inv (hu hx)] at eq
      rw [eq]
      exact hsub (mem_ball.mpr (by rw [dist_zero_right]; exact hsh _ (hb x hx)))
    change G.symm (D (G x)) = x
    rw [hd gmem, id_eq, G.symm_apply_apply]

lemma buildSeq {α : Type*} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop)
    (init : ∃ a, P 0 a)
    (step : ∀ i a, P i a → ∃ b, P (i+1) b ∧ R i a b) :
    ∃ H : ℕ → α, (∀ i, P i (H i)) ∧ ∀ i, R i (H i) (H (i+1)) := by
  classical
  let next (i) (a : {x // P i x}) : {x // P (i+1) x} :=
    ⟨(step i a a.property).choose, (step i a a.property).choose_spec.1⟩
  let F : ∀ i, {x // P i x} := Nat.rec ⟨init.choose, init.choose_spec⟩ next
  exact ⟨fun i => (F i).val, fun i => (F i).property,
    fun i => (step i (F i).val (F i).property).choose_spec.2⟩

lemma chart {p q : M} (hpq : p ≠ q) [ChartedSpace E M] :
    ∃ e : OpenPartialHomeomorph E M, (∀ x, x ∈ e.source) ∧ e 0 = p ∧ q ∉ e.target := by
  let c := chartAt E p
  have hp : p ∈ c.source := mem_chart_source E p
  have hu : c.target ∩ c.symm ⁻¹' ({q}ᶜ : Set M) ∈ 𝓝 (c p) :=
    inter_mem (c.open_target.mem_nhds (c.map_source hp))
      ((c.continuousAt_symm (c.map_source hp)).preimage_mem_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds (by rwa [c.left_inv hp])))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hu
  let b : OpenPartialHomeomorph E E := .univBall (c p) r
  have hs (x) : x ∈ b.source := by simp [b]
  have ht : b.target ⊆ c.target ∩ c.symm ⁻¹' ({q}ᶜ : Set M) := by
    rwa [show b.target = ball (c p) r from OpenPartialHomeomorph.univBall_target _ hr]
  refine ⟨b.trans c.symm, fun x => ⟨hs x, (ht (b.map_source (hs x))).1⟩, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_apply, show b 0 = c p from
          OpenPartialHomeomorph.univBall_apply_zero _ _, c.left_inv hp]
  · intro h
    have hq : c.symm (c q) ≠ q := (ht h.2).2
    exact hq (c.left_inv h.1)

-- Stabilization on model balls gives local agreement with a single open chart.
lemma glue (e : OpenPartialHomeomorph E M) (hs : ∀ x, x ∈ e.source)
    {q : M} (hq : q ∉ e.target) (H : ℕ → M ≃ₜ M) (fix : ∀ i, H i q = q)
    (stable : ∀ (i : ℕ) x, ‖x‖ ≤ (i : ℝ) → (H (i+1)).symm (e x) = (H i).symm (e x))
    (covers : ∀ y, y ≠ q → ∃ i, H i y ∈ e.target ∧ ∀ j ≥ i, H j y = H i y) :
    Nonempty (OnePoint E ≃ₜ M) := by
  choose N hN using fun x : E => exists_nat_gt ‖x‖
  let g (x : E) := (H (N x)).symm (e x)
  have same (i : ℕ) (x : E) (hx : ‖x‖ ≤ (i : ℝ)) (j : ℕ) (h : i ≤ j) :
      (H j).symm (e x) = (H i).symm (e x) := by
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j hij ih => exact (stable j x (hx.trans (Nat.cast_le.mpr hij))).trans ih
  have agree (i : ℕ) (x : E) (hx : ‖x‖ ≤ (i : ℝ)) : g x = (H i).symm (e x) :=
    (same (N x) x (hN x).le (max (N x) i) (le_max_left _ _)).symm.trans
      (same i x hx _ (le_max_right _ _))
  have inj : Function.Injective g := by
    intro x y h
    let i := max (N x) (N y)
    rw [agree i x ((hN x).le.trans (Nat.cast_le.mpr (le_max_left _ _))),
        agree i y ((hN y).le.trans (Nat.cast_le.mpr (le_max_right _ _)))] at h
    exact e.injOn (hs x) (hs y) ((H i).symm.injective h)
  have loc (x : E) : map g (𝓝 x) = 𝓝 (g x) := by
    have heq : g =ᶠ[𝓝 x] (H (N x)).symm ∘ e := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (hN x)] with y hy
      exact agree _ _ (le_of_lt hy)
    rw [map_congr heq, ← map_map, e.map_nhds_eq (hs x), Homeomorph.map_nhds_eq]
  have hopen := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr (fun x => (loc x).le)) inj
    (IsOpenMap.of_nhds_le (fun x => (loc x).ge))
  refine ⟨OnePoint.equivOfIsEmbeddingOfRangeEq q g hopen.toIsEmbedding ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩ hy
    have eq : e x = q := ((H (N x)).symm_apply_eq.mp hy).trans (fix _)
    exact hq (eq ▸ e.map_source (hs x))
  · intro hy
    obtain ⟨i, hi, hij⟩ := covers y hy
    let x := e.symm (H i y)
    let j := max (N x) i
    refine ⟨x, ?_⟩
    rw [agree j x ((hN x).le.trans (Nat.cast_le.mpr (le_max_left _ _))),
      Homeomorph.symm_apply_eq, hij j (le_max_right _ _)]
    exact e.right_inv hi

-- At step i preserve both the previous compact image and the image of the i-th ball.
lemma engulf [SecondCountableTopology M] (e : OpenPartialHomeomorph E M)
    (hs : ∀ x, x ∈ e.source) {q : M} (hq : q ∉ e.target)
    (move : ∀ {T K : Set M}, IsCompact T → T ⊆ e.target → IsCompact K → q ∉ K →
      ∃ D : M ≃ₜ M, D q = q ∧ MapsTo D K e.target ∧ EqOn D id T) :
    Nonempty (OnePoint E ≃ₜ M) := by
  let X := ({q}ᶜ : Set M)
  haveI : LocallyCompactSpace X := isClosed_singleton.isOpen_compl.locallyCompactSpace
  let C := CompactExhaustion.choice X
  let K (i : ℕ) := Subtype.val '' C i
  have kc (i) : IsCompact (K i) := (C.isCompact i).image continuous_subtype_val
  have kq (i) : q ∉ K i := by
    rintro ⟨x, _, h⟩
    exact x.property h
  let P (i : ℕ) (H : M ≃ₜ M) := H q = q ∧ MapsTo H (K i) e.target
  let R (i : ℕ) (H G : M ≃ₜ M) := EqOn G H (K i) ∧
    ∀ x, ‖x‖ ≤ (i : ℝ) → G.symm (e x) = H.symm (e x)
  have init : ∃ H, P 0 H := by
    obtain ⟨D, hd, hm, _⟩ := move isCompact_empty (empty_subset _) (kc 0) (kq 0)
    exact ⟨D, hd, hm⟩
  have step (i : ℕ) (H : M ≃ₜ M) (h : P i H) : ∃ G, P (i+1) G ∧ R i H G := by
    have he : Continuous e := continuous_iff_continuousAt.mpr (fun x => e.continuousAt (hs x))
    have ht := ((kc i).image H.continuous).union
      ((isCompact_closedBall (0 : E) (i : ℝ)).image he)
    obtain ⟨D, hd, hm, hfix⟩ := move ht (union_subset h.2.image_subset
      (image_subset_iff.mpr (fun x _ => e.map_source (hs x))))
      ((kc (i+1)).image H.continuous) (by
        rintro ⟨x, hx, heq⟩
        exact kq _ (H.injective (heq.trans h.1.symm) ▸ hx))
    refine ⟨H.trans D, ⟨by rw [Homeomorph.trans_apply, h.1, hd],
      fun x hx => hm (mem_image_of_mem H hx)⟩,
      fun x hx => hfix (.inl (mem_image_of_mem H hx)), fun x hx => ?_⟩
    apply (H.trans D).symm_apply_eq.mpr
    rw [Homeomorph.trans_apply, H.apply_symm_apply]
    exact (hfix (.inr (mem_image_of_mem e (mem_closedBall.mpr (by rwa [dist_zero_right]))))).symm
  obtain ⟨H, hP, hR⟩ := buildSeq P R init step
  apply glue e hs hq H (fun i => (hP i).1) (fun i => (hR i).2)
  intro y hy
  obtain ⟨i, hi⟩ := C.exists_mem ⟨y, hy⟩
  have mem (j) (h : i ≤ j) : y ∈ K j := ⟨⟨y, hy⟩, C.subset h hi, rfl⟩
  refine ⟨i, (hP i).2 (mem i le_rfl), fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hij ih => exact ((hR j).1 (mem j hij)).trans ih

lemma ordered [SecondCountableTopology M] {n : ℕ} [ChartedSpace (Model n) M]
    {f : M → ℝ} (hf : Continuous f) {p q : M} (hpq : p ≠ q) (hle : f p ≤ f q)
    (reg : ∀ x, x ≠ p → x ≠ q → TopologicallyRegularAt (n := n) f x) :
    Nonempty (M ≃ₜ Sphere n) := by
  have both (x : M) (hp : x ≠ p) (hq : x ≠ q) :
      (∃ y, f y < f x) ∧ ∃ y, f x < f y := by
    obtain ⟨H, _, h, hx⟩ := lower (reg x hp hq) isClosed_empty (notMem_empty _)
    refine ⟨⟨H x, hx⟩, H.symm x, ?_⟩
    specialize h (H.symm x)
    rw [H.apply_symm_apply] at h
    rcases h with he | he
    · have hfix : H x = x := (H.symm_apply_eq.mp he.symm).symm
      exact False.elim (hx.ne (congrArg f hfix))
    · exact he
  have middle (x : M) (hp : x ≠ p) (hq : x ≠ q) : f p < f x ∧ f x < f q := by
    obtain ⟨⟨y, hy⟩, z, hz⟩ := both x hp hq
    obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn ⟨p, mem_univ _⟩ hf.continuousOn
    obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn ⟨p, mem_univ _⟩ hf.continuousOn
    have hmin : a = p ∨ a = q := by
      by_contra! h
      obtain ⟨w, hw⟩ := (both a h.1 h.2).1
      exact hw.not_ge (ha (mem_univ w))
    have hmax : b = p ∨ b = q := by
      by_contra! h
      obtain ⟨w, hw⟩ := (both b h.1 h.2).2
      exact hw.not_ge (hb (mem_univ w))
    have lo := lt_of_le_of_lt (ha (mem_univ y)) hy
    have hi := lt_of_lt_of_le hz (hb (mem_univ z))
    exact ⟨by rcases hmin with rfl | rfl; exact lo; exact hle.trans_lt lo,
      by rcases hmax with rfl | rfl; exact hi.trans_le hle; exact hi⟩
  obtain ⟨e, hs, he, hq⟩ := chart (E := Model n) hpq
  have sphere : OnePoint (Model n) ≃ₜ Sphere n :=
    onePointEquivSphereOfFinrankEq (by simp [Model])
  suffices h : Nonempty (OnePoint (Model n) ≃ₜ M) from
    h.map fun g => g.symm.trans sphere
  apply engulf e hs hq
  rcases hle.eq_or_lt with h | h
  · intro T K _ _ _ hk
    refine ⟨.refl M, rfl, fun x hx => ?_, fun _ _ => rfl⟩
    have eq : x = p := by
      by_contra hxp
      have hm := middle x hxp (by rintro rfl; exact hk hx)
      exact (hm.1.trans hm.2).ne h
    change x ∈ e.target
    rw [eq, ← he]
    exact e.map_source (hs _)
  · obtain ⟨V, hv, move⟩ := compress hf (p := p) (q := q)
      (fun x hx => by by_cases hq' : x = q; rwa [hq']; exact (middle x hx hq').1)
      (fun x hx => by by_cases hp' : x = p; rwa [hp']; exact (middle x hp' hx).2)
      reg e.open_target (he ▸ e.map_source (hs 0))
    rw [← he] at hv
    exact fun {_ _} => improve e hs hq hv move

end TwoPoles

theorem OMA.solution : type_of% @OMA.S_mo_97747.main := by
  intro n M _ _ _ _ _ f h
  obtain ⟨p, q, hpq, hc⟩ := h
  have reg (x : M) (hp : x ≠ p) (hq : x ≠ q) :
      TopologicallyRegularAt (n := n) f x :=
    Classical.byContradiction fun hn => ((hc x).mp hn).elim hp hq
  rcases le_total (f p) (f q) with hle | hle
  · exact TwoPoles.ordered f.continuous hpq hle reg
  · exact TwoPoles.ordered (n := n) f.continuous hpq.symm hle
      (fun x hq hp => reg x hp hq)
