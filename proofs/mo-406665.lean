import OMAStatements.S_mo_406665

-- Problem: mo-406665
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_406665 Module
open scoped Classical

noncomputable section
namespace HodgeProof

variable {b n : ℕ} {D : Data b}

variable {F : Type} [Field F] [Algebra F ℂ]

-- Extend an automorphism of any subfield, fixing a transcendence basis.
lemma extendAuto (K : IntermediateField F ℂ) (e : K ≃+* K) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : K, σ x = (e x : ℂ) := by
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' K ℂ
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let a := hv.1.aevalEquiv
  let f := (a.symm.toRingEquiv.trans (MvPolynomial.mapEquiv ι e)).trans a.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ f, fun x => ?_⟩
  let S := Algebra.adjoin K (Set.range v)
  have hf : f (algebraMap K S x) = algebraMap K S (e x) := by
    change a (MvPolynomial.map e (a.symm (algebraMap K S x))) = _
    rw [AlgEquiv.commutes]
    change a (MvPolynomial.map e (MvPolynomial.C x)) = _
    rw [MvPolynomial.map_C]
    exact a.commutes (e x)
  change IsAlgClosure.equivOfEquiv ℂ ℂ f (algebraMap S ℂ (algebraMap K S x)) = _
  rw [IsAlgClosure.equivOfEquiv_algebraMap, hf]
  rfl

-- Algebraic elements descend by Galois theory; a transcendental z can be sent to -z.
open IntermediateField in
lemma fixed_in_base (F : Type) [Field F] [CharZero F] [Algebra F ℂ] (z : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) :
    ∃ q : F, algebraMap F ℂ q = z := by
  by_cases hz : IsAlgebraic F z
  · let a : algebraicClosure F ℂ := ⟨z, mem_algebraicClosure_iff.mpr hz⟩
    have : IsGalois F (algebraicClosure F ℂ) :=
      isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
    have ha : a ∈ Set.range (algebraMap F (algebraicClosure F ℂ)) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr
      intro e
      obtain ⟨σ, hσ⟩ := extendAuto _ e.toRingEquiv
      exact Subtype.ext ((hσ a).symm.trans (h σ))
    obtain ⟨q, hq⟩ := ha
    refine ⟨q, ?_⟩
    exact congrArg Subtype.val hq
  · have ht : Transcendental F (-z) := fun hn => hz (by simpa using hn.neg)
    have he : F⟮-z⟯ = F⟮z⟯ := by
      apply le_antisymm
      · exact adjoin_simple_le_iff.mpr (neg_mem (mem_adjoin_simple_self F z))
      · apply adjoin_simple_le_iff.mpr
        simpa only [neg_neg] using neg_mem (mem_adjoin_simple_self F (-z))
    let f := RatFunc.algEquivOfTranscendental z (show Transcendental F z from hz)
    let g := RatFunc.algEquivOfTranscendental (-z) ht
    let e := (f.symm.toRingEquiv.trans g.toRingEquiv).trans (equivOfEq he).toRingEquiv
    obtain ⟨σ, hσ⟩ := extendAuto _ e
    have heq := hσ (f RatFunc.X)
    change σ (f RatFunc.X) = (g (f.symm (f RatFunc.X)) : ℂ) at heq
    rw [AlgEquiv.symm_apply_apply] at heq
    simp only [f, g, RatFunc.algEquivOfTranscendental_X, h] at heq
    have hz0 : z = 0 := by linear_combination heq / 2
    exact ⟨0, by simp [hz0]⟩

lemma evalLine (D : Data b) (x u : V b) (t : ℂ) :
    (D.line x u).eval t = D.vol (x + t • u) := by
  unfold Data.line Data.vol
  induction D.P using MvPolynomial.induction_on with
  | C q => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma volMap (D : Data b) (σ : ℂ ≃+* ℂ) (x : V b) :
    D.vol (σ ∘ x) = σ (D.vol x) := by
  unfold Data.vol
  induction D.P using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma flat (k : Kahler D n) (u : V b) (hu : u ∈ D.A ∨ u ∈ D.B) (t : ℂ) :
    D.vol (D.w + t • u) = D.vol D.w := by
  have he : D.line D.w u = Polynomial.C (D.vol (D.w + u)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
    intro c hc
    have hn : c ≠ 0 := hc.2
    simp only [Set.mem_ofPred_eq, evalLine, Polynomial.eval_C]
    rcases hu with h | h
    · simpa using k.types D.w k.type11 u h 0 D.B.zero_mem c hn
    · simpa using k.types D.w k.type11 0 D.A.zero_mem u h c⁻¹ (inv_ne_zero hn)
  have h0 := evalLine D D.w u 0
  rw [← evalLine, he, Polynomial.eval_C]
  simpa [he] using h0

lemma splitW (k : Kahler D n) (h : finrank ℂ D.H = 1) (hw : D.w ≠ 0)
    (x : V b) : ∃ a : ℂ, ∃ u ∈ D.W, a • D.w + u = x := by
  have eq : Submodule.span ℂ {D.w} = D.H :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr k.type11))
      ((finrank_span_singleton hw).trans h.symm)
  have hx : x ∈ Submodule.span ℂ {D.w} ⊔ D.W := by rw [eq, k.decompose.sup_eq_top]; trivial
  obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨a, u, hu, rfl⟩

lemma vol_ne (k : Kahler D n) : D.vol D.w ≠ 0 := by
  intro h
  simpa [h] using k.positive

-- A transformed pure direction cannot cross W: volume stays nonzero along its line.
lemma stableW (k : Kahler D n) (h : finrank ℂ D.H = 1)
    (van : ∀ v ∈ D.W, D.vol v = 0) (σ : ℂ ≃+* ℂ) (x : V b) (hx : x ∈ D.W) :
    σ ∘ x ∈ D.W := by
  have hw : D.w ≠ 0 := fun he => vol_ne k (van _ (he.symm ▸ D.W.zero_mem))
  obtain ⟨d, y, hy, hdy⟩ := splitW k h hw (σ ∘ D.w)
  have pure : ∀ u : V b, u ∈ D.A ∨ u ∈ D.B → σ ∘ u ∈ D.W := by
    intro u hu
    obtain ⟨a, v, hv, hav⟩ := splitW k h hw (σ ∘ u)
    by_cases ha : a = 0
    · simpa [← hav, ha] using hv
    let t := -d / a
    have hzero : d + t * a = 0 := by simp [t, ha]
    have hm : σ ∘ (D.w + σ.symm t • u) ∈ D.W := by
      have eq : σ ∘ (D.w + σ.symm t • u) = (σ ∘ D.w) + t • (σ ∘ u) := by
        ext i
        simp
      rw [eq, ← hdy, ← hav, smul_add, smul_smul, add_add_add_comm, ← add_smul, hzero,
        zero_smul, zero_add]
      exact D.W.add_mem hy (D.W.smul_mem _ hv)
    have hf := van _ hm
    rw [volMap, flat k u hu, map_eq_zero_iff σ σ.injective] at hf
    exact (vol_ne k hf).elim
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  have eq : σ ∘ (u + v) = (σ ∘ u) + (σ ∘ v) := by ext i; simp
  rw [eq]
  exact D.W.add_mem (pure u (.inl hu)) (pure v (.inr hv))

lemma reflectVol (k : Kahler D n) (c : ℂ) (v : V b) (hv : v ∈ D.W) :
    D.vol (c • D.w + -v) = D.vol (c • D.w + v) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  simpa only [neg_add, inv_neg, inv_one, neg_one_smul, add_comm (-z) (-y)] using
    k.types _ (D.H.smul_mem c k.type11) y hy z hz (-1) (by simp)

lemma reflectMap (k : Kahler D n) (h : finrank ℂ D.H = 1)
    (van : ∀ v ∈ D.W, D.vol v = 0) (σ : ℂ ≃+* ℂ) (c : ℂ)
    (v : V b) (hv : v ∈ D.W) :
    D.vol (c • (σ ∘ D.w) + -v) = D.vol (c • (σ ∘ D.w) + v) := by
  have hr := reflectVol k (σ.symm c) _ (stableW k h van σ.symm v hv)
  have eq : ∀ x : V b, σ ∘ (σ.symm c • D.w + x) = c • (σ ∘ D.w) + σ ∘ x := by
    intro x
    ext i
    simp
  have e1 : σ ∘ (σ.symm ∘ v) = v := by ext i; simp
  have e2 : σ ∘ (-(σ.symm ∘ v)) = -v := by ext i; simp
  have hr' := congrArg σ hr
  rw [← volMap, ← volMap, eq, eq, e1, e2] at hr'
  exact hr'

-- The two symmetries produce a period on the affine slice through w.
lemma uniqueCenter (k : Kahler D n) (hn : 2 ≤ n) (u : V b) (hu : u ∈ D.W)
    (hr : ∀ v ∈ D.W, D.vol (D.w + u + -v) = D.vol (D.w + u + v)) : u = 0 := by
  have hp (v : V b) (hv : v ∈ D.W) :
      D.vol (D.w + (v + (2 : ℂ) • u)) = D.vol (D.w + v) := by
    have h1 := hr (u + v) (D.W.add_mem hu hv)
    rw [show D.w + u + -(u + v) = D.w + -v by abel,
        show D.w + u + (u + v) = D.w + (v + (2 : ℂ) • u) by rw [two_smul]; abel,
        show D.vol (D.w + -v) = D.vol (D.w + v) from by simpa using reflectVol k 1 v hv] at h1
    exact h1.symm
  have hall (v : V b) (hv : v ∈ D.W) (t : ℂ) :
      D.vol (D.w + v + t • u) = D.vol (D.w + v) := by
    have eq : D.line (D.w + v) u = Polynomial.C (D.vol (D.w + v)) := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hinj : Function.Injective (fun m : ℕ => (m : ℂ) * 2) := by
        intro i j hij
        exact_mod_cast mul_right_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hij
      apply (Set.infinite_range_of_injective hinj).mono
      rintro _ ⟨m, rfl⟩
      simp only [Set.mem_ofPred_eq, evalLine, Polynomial.eval_C]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, add_mul, one_mul, add_smul, ← add_assoc, add_assoc D.w v,
          add_assoc D.w, hp _ (D.W.add_mem hv (D.W.smul_mem _ hu)), ← add_assoc]
        exact ih
    rw [← evalLine, eq, Polynomial.eval_C]
  have hinv (v : V b) (hv : v ∈ D.W) : D.second (u + v) = D.second v := by
    have eq : D.line D.w (u + v) = D.line D.w v := by
      apply Polynomial.funext
      intro t
      rw [evalLine, evalLine, smul_add, add_comm (t • u), ← add_assoc]
      exact hall _ (D.W.smul_mem t hv) t
    unfold Data.second
    rw [eq]
  have hz : D.second u = 0 := by
    have eq : D.line D.w u = Polynomial.C (D.vol D.w) := by
      apply Polynomial.funext
      intro t
      rw [evalLine, Polynomial.eval_C]
      simpa using hall 0 D.W.zero_mem t
    simp [Data.second, eq]
  apply k.lefschetz hn u hu
  intro v hv
  rw [hinv v hv, hz, zero_add]

lemma preservesLine (k : Kahler D n) (hn : 2 ≤ n) (h : finrank ℂ D.H = 1)
    (van : ∀ v ∈ D.W, D.vol v = 0) (σ : ℂ ≃+* ℂ) :
    ∃ a : ℂ, a ≠ 0 ∧ σ ∘ D.w = a • D.w := by
  have hw : D.w ≠ 0 := fun he => vol_ne k (van _ (he.symm ▸ D.W.zero_mem))
  obtain ⟨a, u, hu, he⟩ := splitW k h hw (σ ∘ D.w)
  have ha : a ≠ 0 := by
    intro haz
    have hm : σ ∘ D.w ∈ D.W := by simpa [← he, haz] using hu
    have hz := van _ hm
    rw [volMap, map_eq_zero_iff σ σ.injective] at hz
    exact vol_ne k hz
  have hz : a⁻¹ • u = 0 := by
    apply uniqueCenter k hn _ (D.W.smul_mem _ hu)
    intro v hv
    have hr := reflectMap k h van σ a⁻¹ v hv
    rwa [← he, smul_add, inv_smul_smul₀ ha] at hr
  refine ⟨a, ha, ?_⟩
  have hu0 : u = 0 := (smul_eq_zero.mp hz).resolve_left (inv_ne_zero ha)
  rw [← he, hu0, add_zero]

-- Normalize by a nonzero coordinate to remove the scalar in preservesLine.
lemma rationalDirection (k : Kahler D n) (hn : 2 ≤ n) (h : finrank ℂ D.H = 1)
    (van : ∀ v ∈ D.W, D.vol v = 0) :
    ∃ (q : Fin b → ℚ) (r : ℝ), rat q ∈ D.H ∧ ∀ i, D.base i = r * (q i : ℝ) := by
  have hw : D.w ≠ 0 := fun he => vol_ne k (van _ (he.symm ▸ D.W.zero_mem))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  change D.w j ≠ 0 at hj
  have hex (i : Fin b) : ∃ q : ℚ, (q : ℂ) = D.w i / D.w j := by
    suffices ∃ q : ℚ, algebraMap ℚ ℂ q = D.w i / D.w j by simpa using this
    apply fixed_in_base
    intro σ
    obtain ⟨a, ha, he⟩ := preservesLine k hn h van σ
    have hσ (l : Fin b) : σ (D.w l) = a * D.w l := congrFun he l
    rw [map_div₀, hσ, hσ, mul_div_mul_left _ _ ha]
  choose q hq using hex
  refine ⟨q, D.base j, ?_, ?_⟩
  · have heq : rat q = (D.w j)⁻¹ • D.w := by
      funext i
      simp [rat, hq, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact D.H.smul_mem _ k.type11
  · intro i
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_ratCast, hq]
    change D.w i = D.w j * (D.w i / D.w j)
    field_simp

lemma approxLine {q : Fin b → ℚ} {r : ℝ}
    (hq : rat q ∈ D.H) (hr : ∀ i, D.base i = r * (q i : ℝ)) : kodaira D := by
  intro ε hε
  let M : ℝ := (∑ i, |(q i : ℝ)|) + 1
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨s, hs⟩ := exists_rat_near r (div_pos hε hM)
  refine ⟨fun i => s * q i, ?_, ?_⟩
  · have he : rat (fun i => s * q i) = (s : ℂ) • rat q := by
      funext i
      simp [rat]
    rw [he]
    exact D.H.smul_mem _ hq
  · intro i
    have hi : |(q i : ℝ)| ≤ M :=
      (Finset.single_le_sum (f := fun j => |(q j : ℝ)|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
    rw [Rat.cast_mul, hr, ← sub_mul, abs_mul, abs_sub_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) ((lt_div_iff₀ hM).mp hs)

lemma solveVan (k : Kahler D n) (hn : 2 ≤ n) (h : finrank ℂ D.H = 1)
    (van : ∀ v ∈ D.W, D.vol v = 0) : kodaira D := by
  obtain ⟨q, r, hq, hr⟩ := rationalDirection k hn h van
  exact approxLine hq hr

lemma solveZero (k : Kahler D n) (ha : D.A = ⊥) : kodaira D := by
  have hb : D.B = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    have hc := (k.opposite v).mp hv
    rw [ha, Submodule.mem_bot] at hc
    rw [Submodule.mem_bot]
    funext i
    simpa [conjugate] using congrFun hc i
  have hh : D.H = ⊤ := by simpa [Data.W, ha, hb] using k.decompose.sup_eq_top
  intro ε hε
  choose q hq using fun i => exists_rat_near (D.base i) hε
  exact ⟨q, by rw [hh]; trivial, fun i => by rw [abs_sub_comm]; exact hq i⟩

lemma solveTest (k : Kahler D n) (ht : test n (finrank ℂ D.A) (finrank ℂ D.H)) :
    kodaira D := by
  rcases ht with ha | ⟨ho, hh⟩
  · exact solveZero k (Submodule.finrank_eq_zero.mp ha)
  by_cases hn : n < 2
  · exact solveZero k (k.curves hn)
  apply solveVan k (le_of_not_gt hn) hh
  intro v hv
  have hr := reflectVol k 0 v hv
  simp only [zero_smul, zero_add] at hr
  have he := k.homogeneous v (-1)
  rw [neg_one_smul, ho.neg_one_pow, neg_one_mul, hr] at he
  linear_combination he / 2

-- The fixed tensors are determined by the entry at the origin and its partner.
def origin : Cube := fun _ => false

lemma shiftOrigin (x : Cube) : shift x origin = x := by
  funext i
  simp [shift, origin]

lemma shiftFlip (a x : Cube) : shift a (OMA.S_mo_406665.flip x) = OMA.S_mo_406665.flip (shift a x) := by
  funext i
  simp [shift, OMA.S_mo_406665.flip]

lemma shiftInj (a : Cube) : Function.Injective (shift a) := by
  have inv (x : Cube) : shift a (shift a x) = x := by
    funext i
    simp [shift]
  exact Function.LeftInverse.injective (f := shift a) (g := shift a) inv

lemma signShift (a x : Cube) : sign (shift a x) = sign a * sign x := by
  have hp : parity (shift a x) = xor (parity a) (parity x) := by
    unfold parity shift
    generalize a 0 = u, a 1 = v, a 2 = w, x 0 = i, x 1 = j, x 2 = l
    revert u v w i j l
    decide
  unfold sign
  rw [hp]
  cases parity a <;> cases parity x <;> simp

lemma signFlip (x : Cube) : sign (OMA.S_mo_406665.flip x) = -sign x := by
  have hp : parity (OMA.S_mo_406665.flip x) = !(parity x) := by
    unfold parity OMA.S_mo_406665.flip
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  unfold sign
  rw [hp]
  cases parity x <;> simp

lemma fixedFirst (T : Entries) : fixed11 T ↔ ∃ c : ℂ, T = c • identityForm := by
  constructor
  · rintro ⟨hd, hs⟩
    refine ⟨T origin origin, ?_⟩
    funext x y
    by_cases h : y = x
    · subst y
      simpa [shiftOrigin, identityForm] using hs x origin origin
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm h)
      simp [identityForm, h, hd x y i hi]
  · rintro ⟨c, rfl⟩
    constructor
    · intro x y i hi
      have h : y ≠ x := fun e => hi (congrFun e.symm i)
      simp [identityForm, h]
    · intro a x y
      simp [identityForm, (shiftInj a).eq_iff]

lemma fixedSecond (T : Entries) : fixed20 T ↔ ∃ c : ℂ, T = c • pairedForm := by
  constructor
  · rintro ⟨_, hd, hs⟩
    refine ⟨T origin (OMA.S_mo_406665.flip origin), ?_⟩
    funext x y
    by_cases h : y = OMA.S_mo_406665.flip x
    · subst y
      simpa [shiftFlip, shiftOrigin, pairedForm, mul_comm] using hs x origin (OMA.S_mo_406665.flip origin)
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      change y i ≠ !(x i) at hi
      have he : x i = y i := by
        exact (by decide : ∀ a b : Bool, b ≠ !a → a = b) _ _ hi
      simp [pairedForm, h, hd x y i he]
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      have inv (z : Cube) : OMA.S_mo_406665.flip (OMA.S_mo_406665.flip z) = z := by
        funext i
        simp [OMA.S_mo_406665.flip]
      by_cases h : y = OMA.S_mo_406665.flip x
      · subst y
        simp [pairedForm, inv, signFlip]
      · have h' : x ≠ OMA.S_mo_406665.flip y := fun e => h (by rw [e, inv])
        simp [pairedForm, h, h']
    · intro x y i hi
      have h : y ≠ OMA.S_mo_406665.flip x := by
        intro he
        subst y
        simp [OMA.S_mo_406665.flip] at hi
      simp [pairedForm, h]
    · intro a x y
      simp only [Pi.smul_apply, smul_eq_mul, pairedForm, ← shiftFlip, (shiftInj a).eq_iff,
        signShift]
      split <;> ring

lemma oneDimension (p : Entries → Prop) (F : Entries)
    (hp : ∀ T, p T ↔ ∃ c : ℂ, T = c • F) (hf : F ≠ 0) :
    finrank ℂ (Submodule.span ℂ {T | p T}) = 1 := by
  have he : Submodule.span ℂ {T | p T} = Submodule.span ℂ {F} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro T ht
      obtain ⟨c, rfl⟩ := (hp T).mp ht
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    · apply Submodule.span_mono
      exact Set.singleton_subset_iff.mpr ((hp F).mpr ⟨1, (one_smul ℂ F).symm⟩)
  rw [he]
  exact finrank_span_singleton hf

lemma firstDim : dim11 = 1 := by
  apply oneDimension fixed11 identityForm fixedFirst
  intro he
  simpa [identityForm] using congrFun (congrFun he origin) origin

lemma secondDim : dim20 = 1 := by
  apply oneDimension fixed20 pairedForm fixedSecond
  intro he
  simpa [pairedForm, sign, parity, origin] using
    congrFun (congrFun he origin) (OMA.S_mo_406665.flip origin)

end HodgeProof
end

open HodgeProof

theorem OMA.solution : type_of% @OMA.S_mo_406665.main := by
  refine ⟨fun _ _ _ k => solveTest k, fun _ _ _ k => solveVan k,
    fun _ _ => Or.inl rfl, fun T => ⟨fixedFirst T, fixedSecond T⟩,
    firstDim, secondDim, Or.inr ⟨⟨1, rfl⟩, firstDim⟩, ?_⟩
  rw [secondDim]
  exact one_ne_zero
