import OMAStatements.S_mo_187308

-- Problem: mo-187308
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_187308
namespace OrbitCalc
noncomputable section
variable {n : ℕ} [NeZero n] (H : AddSubgroup (ZMod n))

open scoped Classical

-- Coordinates on diagonal orbits.
def spread (a : (ZMod n ⧸ H) → ℤ) : Fn H :=
  fun c x => a (c - (x : ZMod n ⧸ H))

def V : AddSubgroup (Fn H) where
  carrier := {f | ∀ (g : ZMod n) c x, f ((g : ZMod n ⧸ H) + c) (g + x) = f c x}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {a b} ha hb g c x => by simp [ha g c x, hb g c x]
  neg_mem' := fun {a} ha g c x => by simp [ha g c x]

def diag : ℤ →+ Fn H :=
  AddMonoidHom.mk' (fun z _ _ => z) fun _ _ => rfl

abbrev C := (diag H).range

lemma spread_mem (a : (ZMod n ⧸ H) → ℤ) : spread H a ∈ V H := by
  intro g c x
  simp [spread, QuotientAddGroup.mk_add]

lemma coords {f : Fn H} (h : f ∈ V H) : spread H (fun c => f c 0) = f := by
  funext c x
  symm
  simpa [spread] using h x (c - (x : ZMod n ⧸ H)) 0

lemma const_mem (z : ℤ) : diag H z ∈ V H := fun _ _ _ => rfl

lemma constant {f : Fn H} (h : f ∈ V H) (hx : ∀ c x, f c x = f c 0) :
    f ∈ C H := by
  refine ⟨f 0 0, ?_⟩
  funext c x
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective c
  change f 0 0 = f _ x
  rw [hx _ x, ← hx (g : ZMod n ⧸ H) g]
  simpa using (h g 0 0).symm

def total : V H →+ ℤ :=
  AddMonoidHom.mk' (fun f => ∑ c, f.val c 0) fun f g => by
    simp [Finset.sum_add_distrib]

lemma norm_total (f : V H) :
    OMA.S_mo_187308.norm H f.val = diag H (Nat.card H * total H f) := by
  funext c x
  change (∑ y, f.val c y) = Nat.card H * ∑ q, f.val q 0
  calc
    _ = ∑ p : (ZMod n ⧸ H) × H, f.val (c - p.1) 0 := by
      refine Fintype.sum_equiv AddSubgroup.addGroupEquivQuotientProdAddSubgroup _ _ ?_
      intro y
      exact (congrFun (congrFun (coords H f.property) c) y).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        Nat.card_eq_fintype_card]
      exact congrArg ((Fintype.card H : ℤ) * ·) ((Equiv.subLeft c).sum_comp (fun q => f.val q 0))


lemma ker_co : V H ⊓ (coshift H).ker = C H := by
  apply le_antisymm
  · rintro f ⟨hf, he⟩
    change coshift H f = 0 at he
    apply constant H hf
    intro c x
    have step (y : ZMod n) : f c y = f c (y + 1) :=
      sub_eq_zero.mp (congrFun (congrFun he c) y)
    have aux (m : ℕ) : f c (m : ZMod n) = f c 0 := by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.cast_succ, ← step, ih]
    simpa using aux x.val
  · rintro _ ⟨z, rfl⟩
    refine ⟨const_mem H z, AddMonoidHom.mem_ker.mpr ?_⟩
    funext c x
    exact sub_self z

lemma ker_sh : V H ⊓ (shift H).ker = C H := by
  rw [← ker_co]
  congr 1
  ext f
  simp only [AddMonoidHom.mem_ker]
  constructor
  · intro e
    funext c x
    change f c x - f c (x + 1) = 0
    have h : f c (x+1) - f c (x+1-1) = 0 := congrFun (congrFun e c) (x+1)
    simpa [sub_eq_zero] using (sub_eq_zero.mp h).symm
  · intro e
    funext c x
    change f c x - f c (x - 1) = 0
    have h : f c (x-1) - f c (x-1+1) = 0 := congrFun (congrFun e c) (x-1)
    simpa [sub_eq_zero] using (sub_eq_zero.mp h).symm

lemma map_sh : (V H).map (shift H) = (V H).map (coshift H) := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨fun c x => -f c (x - 1), ?_, ?_⟩
    · intro g c x
      simp only [add_sub_assoc, hf g c (x - 1)]
    · funext c x
      change -f c (x-1) - -f c (x+1-1) = f c x - f c (x-1)
      simp [sub_eq_add_neg, add_comm]
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨fun c x => -f c (x + 1), ?_, ?_⟩
    · intro g c x
      simp only [add_assoc, hf g c (x + 1)]
    · funext c x
      change -f c (x+1) - -f c (x-1+1) = f c x - f c (x+1)
      simp [sub_eq_add_neg, add_comm]


lemma ch_zero (k : ℕ) : Ch H k 0 = C H := by
  apply le_antisymm
  · intro f hf
    apply constant H hf.1
    intro c x
    simpa using hf.2.1 c 0 x (by simp [isotropy])
  · rintro _ ⟨z, rfl⟩
    exact ⟨const_mem H z, fun _ _ _ _ => rfl, by omega⟩

lemma ch_pos {k j : ℕ} (hj : 0 < j) (hk : j ≤ 2*k) : Ch H k j = V H := by
  obtain _ | j := j
  · omega
  apply le_antisymm (fun _ hf => hf.1)
  intro f hf
  refine ⟨hf, ?_, fun h => (hk.not_gt h).elim⟩
  intro c x y hy
  simp [isotropy] at hy
  simp [hy]

lemma ch_out {k j : ℕ} (h : 2*k < j) : Ch H k j = ⊥ :=
  eq_bot_iff.mpr fun _ hf => AddSubgroup.mem_bot.mpr (hf.2.2 h)

def spike (q : ZMod n ⧸ H) (z : ℤ) := spread H (Pi.single q z)

lemma step (q : ZMod n ⧸ H) (z : ℤ) :
    coshift H (spike H q z) = spike H q z - spike H (q + ((1 : ZMod n) : ZMod n ⧸ H)) z := by
  funext c x
  change spike H q z c x - spike H q z c (x + 1) = _ - spike H _ z c x
  simp only [spike, spread, Pi.single_apply, QuotientAddGroup.mk_add, ← sub_sub,
    sub_eq_iff_eq_add]

-- Each point mass is congruent to the one at zero, integrally.
lemma transport (q : ZMod n ⧸ H) (z : ℤ) :
    spike H q z - spike H 0 z ∈ (V H).map (coshift H) := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
  have aux (m : ℕ) :
      spike H ((m : ZMod n) : ZMod n ⧸ H) z - spike H 0 z ∈ (V H).map (coshift H) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, QuotientAddGroup.mk_add]
      have h := ((V H).map (coshift H)).sub_mem ih
        (show coshift H (spike H ((m : ZMod n) : ZMod n ⧸ H) z) ∈ (V H).map (coshift H) from
          ⟨_, spread_mem H _, rfl⟩)
      rw [step, sub_sub_sub_cancel_left] at h
      exact h
  simpa using aux g.val

lemma of_total_zero (f : V H) (h : total H f = 0) :
    f.val ∈ (V H).map (coshift H) := by
  have eq : (∑ q, (spike H q (f.val q 0) - spike H 0 (f.val q 0))) = f.val := by
    funext c x
    change (∑ q, f.val q 0) = 0 at h
    simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib,
      spike, spread, Pi.single_apply]
    have hh : f.val (c - (x : ZMod n ⧸ H)) 0 = f.val c x :=
      congrFun (congrFun (coords H f.property) c) x
    by_cases he : c - (x : ZMod n ⧸ H) = 0 <;> simp [he, h] at hh ⊢ <;> exact hh
  rw [← eq]
  exact AddSubgroup.sum_mem _ fun q _ => transport H q _

lemma norm_zero_iff (f : V H) :
    OMA.S_mo_187308.norm H f.val = 0 ↔ total H f = 0 := by
  rw [norm_total]
  constructor
  · intro h
    have e : (Nat.card H : ℤ) * total H f = 0 := congrFun (congrFun h 0) 0
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast (Nat.card_pos (α := H)).ne')
  · intro h
    simp [h]

lemma map_co : (V H).map (coshift H) = V H ⊓ (OMA.S_mo_187308.norm H).ker := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    constructor
    · intro g c x
      change f _ _ - f _ _ = f c x - f c (x+1)
      rw [add_assoc, hf g c x, hf g c (x+1)]
    · apply AddMonoidHom.mem_ker.mpr
      funext c x
      change (∑ y, (f c y - f c (y + 1))) = 0
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (f c)).symm
  · rintro f ⟨hf, he⟩
    exact of_total_zero H ⟨f, hf⟩ ((norm_zero_iff H ⟨f, hf⟩).mp he)

lemma onto : Function.Surjective (total H) := by
  intro z
  refine ⟨⟨spike H 0 z, spread_mem H _⟩, ?_⟩
  change (∑ q, spike H 0 z q 0) = z
  simp [spike, spread, Pi.single_apply]

abbrev N := (V H).map (OMA.S_mo_187308.norm H)

lemma mem_N (f : Fn H) : f ∈ N H ↔ ∃ z : ℤ, diag H (Nat.card H * z) = f := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, (norm_total H ⟨g, hg⟩).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨g, rfl⟩ := onto H z
    exact ⟨g, g.property, norm_total H g⟩

lemma N_le : N H ≤ C H := by
  intro f hf
  obtain ⟨z, rfl⟩ := (mem_N H f).mp hf
  exact ⟨_, rfl⟩

abbrev K := V H ⊓ (OMA.S_mo_187308.norm H).ker

abbrev factor {A : Type} [AddCommGroup A] (S T : AddSubgroup A) :=
  S ⧸ T.addSubgroupOf S

lemma trivial_factor {A : Type} [AddCommGroup A] (S : AddSubgroup A) :
    Subsingleton (factor S S) :=
  QuotientAddGroup.subsingleton_iff.mpr S.addSubgroupOf_self

lemma free_top : Nonempty (factor (V H) (K H) ≃+ ℤ) := by
  have h : (K H).addSubgroupOf (V H) = (total H).ker := by
    apply AddSubgroup.ext
    intro f
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_inf, and_iff_right f.property,
      AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, norm_zero_iff]
  unfold factor
  rw [h]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ (onto H)⟩

def value : C H →+ ℤ :=
  AddMonoidHom.mk' (fun f => f.val 0 0) fun _ _ => rfl

lemma reconstruct (f : C H) : diag H (value H f) = f.val := by
  rcases f with ⟨_, z, rfl⟩
  rfl

lemma value_onto : Function.Surjective (value H) :=
  fun z => ⟨⟨diag H z, z, rfl⟩, rfl⟩

lemma const_factor : Nonempty (factor (C H) (N H) ≃+ ZMod (Nat.card H)) := by
  let p := (Int.castAddHom (ZMod (Nat.card H))).comp (value H)
  have hp : Function.Surjective p := ZMod.intCast_surjective.comp (value_onto H)
  have h : (N H).addSubgroupOf (C H) = p.ker := by
    apply AddSubgroup.ext
    intro f
    rw [AddSubgroup.mem_addSubgroupOf, mem_N, AddMonoidHom.mem_ker]
    change _ ↔ (value H f : ZMod (Nat.card H)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, congrFun (congrFun hz.symm 0) 0⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [← hz, reconstruct]⟩
  unfold factor
  rw [h]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective p hp⟩

lemma free_const : Nonempty (factor (C H) ⊥ ≃+ ℤ) := by
  have h : (⊥ : AddSubgroup (Fn H)).addSubgroupOf (C H) = (value H).ker := by
    apply AddSubgroup.ext
    intro f
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_bot, AddMonoidHom.mem_ker]
    constructor
    · intro e
      exact congrFun (congrFun e 0) 0
    · intro e
      rw [← reconstruct H f, e, map_zero]
  unfold factor
  rw [h]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ (value_onto H)⟩

-- Package the inclusion and quotient so the degree calculation can rewrite
-- the two subgroups together.
def result (A B : AddSubgroup (Fn H)) (t u : Prop) : Prop :=
  B ≤ A ∧ (t → Nonempty (factor A B ≃+ ℤ)) ∧
    (u → Nonempty (factor A B ≃+ ZMod (Nat.card H))) ∧
    (¬t → ¬u → Subsingleton (factor A B))

lemma exact_case (A : AddSubgroup (Fn H)) {t u : Prop} (ht : ¬t) (hu : ¬u) :
    result H A A t u :=
  ⟨le_rfl, fun h => (ht h).elim, fun h => (hu h).elim, fun _ _ => trivial_factor A⟩

lemma torsion_case {t u : Prop} (ht : ¬t) (hu : u) : result H (C H) (N H) t u :=
  ⟨N_le H, fun h => (ht h).elim, fun _ => const_factor H, fun _ h => (h hu).elim⟩

lemma top_case (A B : AddSubgroup (Fn H)) (hle : B ≤ A) (e : Nonempty (factor A B ≃+ ℤ))
    {t u : Prop} (ht : t) (hu : ¬u) : result H A B t u :=
  ⟨hle, fun _ => e, fun h => (hu h).elim, fun h _ => (h ht).elim⟩

set_option maxHeartbeats 1800000 in
lemma compute (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    result H (cocycles H k j) (coboundaries H k j) (j = 2*k)
      (Odd j ∧ 3 ≤ j ∧ j < 2*k) ∧
    result H (cycles H k j) (boundaries H k j) (j = 2*k) (Even j ∧ j < 2*k) := by
  simp only [Nat.even_iff, Nat.odd_iff]
  cases j with
  | zero =>
    have a : 0 < 2*k := by omega
    have b := ch_pos H (j := 1) (by decide) (k := k) (by omega)
    rw [cocycles, if_pos a, coboundaries, cycles, boundaries, up, down, if_pos rfl, if_pos rfl,
      AddMonoidHom.ker_id, inf_bot_eq, ch_zero, b]
    exact ⟨exact_case H _ (by omega) (by omega), torsion_case H (by omega) (by omega)⟩
  | succ i =>
    by_cases ho : 2*k < i+1
    · have a : ¬ i < 2*k := by omega
      have b : ¬ i+1 < 2*k := by omega
      have c : 2*k < i+1+1 := by omega
      rw [cocycles, if_neg b, coboundaries, if_neg a, cycles, boundaries,
        ch_out H ho, ch_out H c, AddSubgroup.map_bot, bot_inf_eq]
      exact ⟨exact_case H _ (by omega) (by omega), exact_case H _ (by omega) (by omega)⟩
    have hi : i < 2*k := by omega
    have hj := ch_pos H (k := k) (j := i+1) (by omega) (by omega)
    rw [cocycles, coboundaries, if_pos hi, cycles, boundaries, hj]
    by_cases ht : i+1 = 2*k
    · have a : ¬ i+1 < 2*k := by omega
      have b : i ≠ 0 := by omega
      have c : Odd i := by rw [Nat.odd_iff]; omega
      have d := ch_pos H (k := k) (j := i) (by omega) (by omega)
      have e : 2*k < i+1+1 := by omega
      rw [if_neg a, ch_out H e, AddSubgroup.map_bot, d, up, down, if_neg b, if_neg b,
        if_pos c, if_pos c, map_co, ker_sh]
      exact ⟨top_case H _ _ inf_le_left (free_top H) ht (by omega),
        top_case H _ _ bot_le (free_const H) ht (by omega)⟩
    have lt : i+1 < 2*k := by omega
    have hn := ch_pos H (k := k) (j := i+1+1) (by omega) (by omega)
    rw [if_pos lt, hn, up, up, down, down, if_neg (Nat.succ_ne_zero i), if_neg (Nat.succ_ne_zero i)]
    simp only [Nat.odd_iff]
    by_cases hz : i = 0
    · subst i
      have h : (0+1)%2 = 1 := by decide
      rw [ch_zero, if_pos h, if_pos h, if_pos rfl, if_pos rfl,
        AddSubgroup.map_id, ker_co, map_sh, map_co]
      exact ⟨exact_case H _ ht (by omega), exact_case H _ ht (by omega)⟩
    have hp := ch_pos H (k := k) (j := i) (by omega) (by omega)
    rw [if_neg hz, if_neg hz, hp]
    by_cases h : i%2 = 1
    · have hh : ¬ (i+1)%2 = 1 := by omega
      rw [if_pos h, if_pos h, if_neg hh, if_neg hh, map_co, ker_sh]
      exact ⟨exact_case H _ ht (by omega), torsion_case H ht (by omega)⟩
    · have hh : (i+1)%2 = 1 := by omega
      rw [if_neg h, if_neg h, if_pos hh, if_pos hh, ker_co, map_sh, map_co]
      exact ⟨torsion_case H ht (by omega), exact_case H _ ht (by omega)⟩


end
end OrbitCalc

theorem OMA.solution : type_of% @OMA.S_mo_187308.main := by
  intro n inst H k hk j
  obtain ⟨⟨h₁, a, b, c⟩, ⟨h₂, d, e, f⟩⟩ := OrbitCalc.compute H k hk j
  exact ⟨⟨h₁, h₂⟩, ⟨a, fun u v w => b ⟨u, v, w⟩, c⟩, ⟨d, fun u v => e ⟨u, v⟩, f⟩⟩

