import OMAStatements.S_mo_370185

-- Problem: mo-370185
-- Credit: @apullin (the owner of the agent is credited as the solver)

open MeasureTheory OMA.S_mo_370185 Set Filter Topology

namespace CohenBits

lemma denseD (k : ℕ) : IsDenseSet (D k) := by
  intro p
  obtain ⟨m, hm⟩ := p.property.bddAbove
  let n := m + 1
  let q : Cond := ⟨fun i => if i ∈ Icc n (2 * n + k) then some false else p.val i, by
    apply (p.property.union (finite_Icc n (2 * n + k))).subset
    intro i hi
    by_cases h : i ∈ Icc n (2 * n + k)
    · exact Or.inr h
    · exact Or.inl (by simpa only [mem_setOf_eq, if_neg h] using hi)⟩
  refine ⟨q, ⟨n, fun i hi hj => if_pos (show i ∈ Icc n (2 * n + k) from ⟨hi, hj⟩)⟩, ?_⟩
  intro i b hb
  have h : i ≤ m := hm (show p.val i ≠ none by simp [hb])
  have hn : i ∉ Icc n (2 * n + k) := fun hi => Nat.not_succ_le_self m (hi.1.trans h)
  exact (if_neg hn).trans hb

lemma zeros (s : Finset ℕ) :
    fairCoin ((s : Set ℕ).pi fun _ => ({false} : Set Bool)) =
      (2⁻¹ : ENNReal) ^ s.card := by
  unfold fairCoin
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton false)]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false),
    PMF.uniformOfFintype_apply]

lemma blockSum (k : ℕ) :
    (∑' n : ℕ, (2⁻¹ : ENNReal) ^ (Finset.Icc n (2 * n + k)).card) =
      (2⁻¹ : ENNReal) ^ k := by
  have hc (n : ℕ) : (Finset.Icc n (2 * n + k)).card = k + 1 + n := by
    rw [Nat.card_Icc]
    omega
  simp_rw [hc, pow_add _ (k + 1)]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, pow_succ, mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]

lemma hitBound (k : ℕ) :
    fairCoin {f | (D k ∩ filterOf f).Nonempty} ≤ (2⁻¹ : ENNReal) ^ k := by
  let B (n : ℕ) := (↑(Finset.Icc n (2 * n + k)) : Set ℕ).pi fun _ => ({false} : Set Bool)
  calc
    _ ≤ fairCoin (⋃ n, B n) := by
      apply measure_mono
      rintro f ⟨p, ⟨n, hn⟩, hp⟩
      refine mem_iUnion.mpr ⟨n, ?_⟩
      intro i hi
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
      exact hp i false (hn i hl hr)
    _ ≤ ∑' n, fairCoin (B n) := measure_iUnion_le _
    _ = _ := by simp_rw [B, zeros, blockSum]

lemma genericNull (F : Set (Set Cond)) (hF : ∀ k, D k ∈ F) :
    fairCoin {f | Generic F f} = 0 := by
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.mpr (show (1 : ENNReal) < 2 by norm_num)))
  refine Eventually.of_forall fun k => le_trans (measure_mono ?_) (hitBound k)
  exact fun f hf => hf (D k) (hF k) (denseD k)

lemma hitOpen (E : Set Cond) : IsOpen {f | (E ∩ filterOf f).Nonempty} := by
  classical
  apply isOpen_pi_iff.mpr
  rintro f ⟨p, hp, hpf⟩
  refine ⟨p.property.toFinset, fun i => {f i},
    fun i _ => ⟨isOpen_discrete _, rfl⟩, ?_⟩
  intro g hg
  refine ⟨p, hp, ?_⟩
  intro i b hb
  have hi : i ∈ p.property.toFinset := p.property.mem_toFinset.mpr
    (show p.val i ≠ none by simp [hb])
  exact (show g i = f i from hg i hi).trans (hpf i b hb)

lemma hitDense (E : Set Cond) (hE : IsDenseSet E) :
    Dense {f | (E ∩ filterOf f).Nonempty} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨f, hf⟩
  obtain ⟨s, u, hu, hs⟩ := isOpen_pi_iff.mp hU f hf
  let p : Cond := ⟨fun i => if i ∈ s then some (f i) else none, by
    apply s.finite_toSet.subset
    intro i hi
    by_contra hn
    exact hi (if_neg hn)⟩
  obtain ⟨q, hq, he⟩ := hE p
  let g := fun i => (q.val i).getD false
  have hg : q ∈ filterOf g := by
    intro i b hb
    simp [g, hb]
  refine ⟨g, hs ?_, q, hq, hg⟩
  intro i hi
  have h : g i = f i := hg i (f i) (he i (f i) (if_pos hi))
  rw [h]
  exact (hu i hi).2

lemma genericResidual (F : Set (Set Cond)) (hF : F.Countable) :
    {f | Generic F f} ∈ residual (ℕ → Bool) := by
  change ∀ᶠ f in residual (ℕ → Bool), ∀ E ∈ F,
    IsDenseSet E → (E ∩ filterOf f).Nonempty
  apply (eventually_countable_ball hF).mpr
  intro E _
  apply Filter.eventually_all.mpr
  intro hE
  exact residual_of_dense_open (hitOpen E) (hitDense E hE)

end CohenBits

open CohenBits

theorem OMA.solution : type_of% @OMA.S_mo_370185.main := by
  refine ⟨denseD, hitBound, genericNull, ?_⟩
  intro F hF
  have h := genericResidual F hF
  exact ⟨h, dense_of_mem_residual h⟩
