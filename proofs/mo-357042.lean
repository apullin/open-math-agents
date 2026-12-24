import OMAStatements.S_mo_357042

open OMA.S_mo_357042 SemidirectProduct Matrix
namespace FrobeniusPair

noncomputable section
abbrev V := Fin 2 → ℂ
abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) ℂ

lemma eigenOn (f : Module.End ℂ V) (W : Submodule ℂ V) (hne : W ≠ ⊥)
    (h : ∀ x ∈ W, f x ∈ W) :
    ∃ x ∈ W, x ≠ 0 ∧ ∃ c : ℂ, f x = c • x := by
  haveI := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrict h)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  exact ⟨x, x.property, fun e => hx.2 (Subtype.ext e), c,
    congrArg Subtype.val hx.apply_eq_smul⟩

variable {A : Type} [CommGroup A]

def joint (f : A → Module.End ℂ V) (s : Finset A) (c : A → ℂ) : Submodule ℂ V :=
  ⨅ i ∈ s, (f i).eigenspace (c i)

lemma mem_joint {f : A → Module.End ℂ V} {s : Finset A} {c : A → ℂ} {v : V} :
    v ∈ joint f s c ↔ ∀ i ∈ s, f i v = c i • v := by
  simp [joint, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

-- Restrict each new operator to the joint eigenspace already obtained.
lemma common (f : A → Module.End ℂ V)
    (h : ∀ i j x, f i (f j x) = f j (f i x)) (s : Finset A) :
    ∃ c, joint f s c ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [joint]⟩
  | @insert i s hi ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨x, hx, hn, b, hb⟩ := eigenOn (f i) _ hc (by
      intro v hv
      apply mem_joint.mpr
      intro j hj
      rw [h, mem_joint.mp hv j hj, map_smul])
    refine ⟨Function.update c i b, (Submodule.ne_bot_iff _).mpr ⟨x, mem_joint.mpr ?_, hn⟩⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa using hb
    · rw [Function.update_of_ne (show j ≠ i by grind)]
      exact mem_joint.mp hx j hj

def line (v : V) (hv : v ≠ 0) : Subgroup GL2 where
  carrier := {M | ∃ c : ℂ, M.val *ᵥ v = c • v}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro M N ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b * a, by rw [Units.val_mul, ← mulVec_mulVec, hb, mulVec_smul, ha, mul_smul]⟩
  inv_mem' := by
    rintro M ⟨c, hc⟩
    have e : v = c • (M⁻¹.val *ᵥ v) := by
      rw [← mulVec_smul, ← hc, mulVec_mulVec, Units.inv_mul, one_mulVec]
    have hn : c ≠ 0 := fun h => hv (by simpa [h] using e)
    exact ⟨c⁻¹, (inv_smul_eq_iff₀ hn).mpr e |>.symm⟩

variable {G : Type} [Group G] {φ : G →* MulAut A}

-- Stability under the inverse generator would give an eigenline for the whole group.
lemma moves [Fintype A] (t : G) (ht : ∀ g, ∃ n : ℤ, t ^ n = g)
    (ρ : SemidirectProduct A G φ →* GL2) (hir : IsIrrep2 ρ) :
    ∃ (v : V) (χ : A →* ℂˣ), v ≠ 0 ∧
      (∀ a, (ρ (inl a)).val *ᵥ v = (χ a : ℂ) • v) ∧
      ¬ ∀ a, (ρ (inl a)).val *ᵥ ((ρ (inr t))⁻¹.val *ᵥ v) =
        (χ a : ℂ) • ((ρ (inr t))⁻¹.val *ᵥ v) := by
  let f := fun a : A => (ρ (inl a)).val.mulVecLin
  obtain ⟨c, hc⟩ := common f (by
    intro i j x
    simp only [f, mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_comm i j])
    Finset.univ
  let T := (ρ (inr t))⁻¹
  have hm : ¬ ∀ x ∈ joint f Finset.univ c, T.val.mulVecLin x ∈ joint f Finset.univ c := by
    intro h
    obtain ⟨x, hx, hn, b, hb⟩ := eigenOn _ _ hc h
    apply hir x hn
    intro g
    change ρ g ∈ line x hn
    rw [← inl_left_mul_inr_right g, map_mul]
    refine (line x hn).mul_mem ⟨c _, mem_joint.mp hx _ (Finset.mem_univ _)⟩ ?_
    have hT : T ∈ line x hn := ⟨b, hb⟩
    obtain ⟨n, he⟩ := ht g.right
    rw [← he, map_zpow, map_zpow]
    exact (line x hn).zpow_mem (inv_mem_iff.mp hT) n
  push Not at hm
  obtain ⟨v, hv, hw⟩ := hm
  have hn : v ≠ 0 := by
    rintro rfl
    simp at hw
  have he (a : A) : (ρ (inl a)).val *ᵥ v = c a • v :=
    mem_joint.mp hv a (Finset.mem_univ _)
  let χ : A →* ℂ := {
    toFun := c
    map_one' := smul_left_injective ℂ hn (by dsimp; rw [← he]; simp)
    map_mul' := fun a b => smul_left_injective ℂ hn (by
      dsimp
      rw [← he, map_mul, map_mul, Units.val_mul, ← mulVec_mulVec, he, mulVec_smul,
        he, mul_comm, mul_smul]) }
  exact ⟨v, χ.toHomUnits, hn, he, fun h => hw (mem_joint.mpr fun a _ => h a)⟩

lemma changeBasis (w v : V) (hn : v ≠ 0) (hw : ∀ a : ℂ, a • v ≠ w) :
    ∃ B : GL2, ∀ (M : GL2) (x y : ℂ), M.val *ᵥ w = x • w → M.val *ᵥ v = y • v →
      (B * M * B⁻¹).val = diagonal ![x, y] := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => ![w,v] j i
  have hP : IsUnit P := linearIndependent_cols_iff_isUnit.mp
    (linearIndependent_fin2.mpr ⟨hn, hw⟩)
  refine ⟨hP.unit⁻¹, fun M x y hx hy => ?_⟩
  have e : M.val * P = P * diagonal ![x,y] := by
    ext i j
    rw [mul_diagonal]
    fin_cases j
    · change (M.val *ᵥ w) i = w i * x
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_comm]
    · change (M.val *ᵥ v) i = v i * y
      rw [hy, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [inv_inv, mul_assoc, Units.val_mul, Units.val_mul, hP.unit_spec, e,
    ← mul_assoc, show hP.unit⁻¹.val * P = 1 from Units.inv_mul hP.unit, one_mul]

lemma detConj (X Y : GL2) : (X * Y * X⁻¹).val.det = Y.val.det := by
  rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_inv, det_conj X.isUnit]

lemma pair [Fintype A] (t : G) (ht : ∀ g, ∃ n : ℤ, t ^ n = g)
    (m : ℕ) (hφ : ∀ a, φ t a = a ^ m)
    (ρ : SemidirectProduct A G φ →* GL2) (hir : IsIrrep2 ρ) :
    ∃ (B : GL2) (χ₁ χ₂ : A →* ℂˣ),
      χ₁ ≠ χ₂ ∧ (∀ a, χ₂ a = χ₁ a ^ m ∧ χ₁ a = χ₂ a ^ m) ∧
      (∀ a, (B * ρ (inl a) * B⁻¹).val = diagonal ![(χ₁ a : ℂ), (χ₂ a : ℂ)]) := by
  obtain ⟨v, χ, hn, he, hw⟩ := moves t ht ρ hir
  let T := ρ (inr t)
  let w := T⁻¹.val *ᵥ v
  let ξ := χ.comp (φ t).toMonoidHom
  have hconj (a : A) : ρ (inl (φ t a)) = T * ρ (inl a) * T⁻¹ := by
    rw [inl_aut, map_mul, map_mul, map_inv, map_inv]
  have he' (a : A) : (ρ (inl a)).val *ᵥ w = (ξ a : ℂ) • w := by
    have e : ρ (inl a) * T⁻¹ = T⁻¹ * ρ (inl (φ t a)) := by
      rw [hconj, ← mul_assoc, inv_mul_cancel_left]
    unfold w
    rw [mulVec_mulVec, ← Units.val_mul, e, Units.val_mul, ← mulVec_mulVec, he, mulVec_smul]
    rfl
  obtain ⟨B, hB⟩ := changeBasis w v hn (by
    intro a ha
    apply hw
    intro b
    change (ρ (inl b)).val *ᵥ w = (χ b : ℂ) • w
    rw [← ha, mulVec_smul, he, smul_comm])
  have hd (a : A) := hB (ρ (inl a)) _ _ (he' a) (he a)
  have hpow (a : A) : ξ a = χ a ^ m := by
    change χ (φ t a) = _
    rw [hφ, map_pow]
  refine ⟨B, ξ, χ, fun h => hw (by rw [h] at he'; exact he'), fun a => ⟨?_, hpow a⟩, hd⟩
  -- Conjugation preserves the determinant, so the product of the characters is fixed.
  have det (b : A) : (ρ (inl b)).val.det = (ξ b : ℂ) * (χ b : ℂ) := by
    rw [← detConj B, hd, det_diagonal, Fin.prod_univ_two]
    rfl
  have e := det (φ t a)
  rw [hconj, detConj, det] at e
  have eq : ξ a * χ a = ξ (φ t a) * ξ a := Units.ext e
  rw [mul_comm, hφ, map_pow] at eq
  exact mul_right_cancel eq

lemma fixed_iff {n : ℕ} (hn : 0 < n) (a : A) :
    a ^ n = a ↔ orderOf a ∣ n - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← pow_sub_one_mul hn.ne', mul_eq_right]

lemma fixed_of_dvd [Fintype A] {n : ℕ} (hn : 0 < n) (h : Fintype.card A ∣ n - 1)
    (a : A) : a ^ n = a :=
  (fixed_iff hn a).mpr (orderOf_dvd_card.trans h)

lemma tame {p n d : ℕ} (hp : p.Prime) (hn : 0 < n) (h : d ∣ p ^ n - 1) :
    Nat.Coprime p d :=
  Nat.Coprime.of_dvd_right h (Nat.Coprime.of_dvd_left (dvd_pow_self p hn.ne')
    ((Nat.coprime_self_sub_right (one_le_pow₀ hp.one_le)).mpr (Nat.coprime_one_right _)))

lemma consequences [Fintype A] (t : G) {m : ℕ} (hm : 0 < m) (hφ : ∀ a, φ t a = a ^ m)
    (ρ : SemidirectProduct A G φ →* GL2)
    (hf : ∀ a, ρ (inl a) = 1 → a = 1)
    (B : GL2) (ξ χ : A →* ℂˣ) (hne : ξ ≠ χ)
    (hpow : ∀ a, χ a = ξ a ^ m ∧ ξ a = χ a ^ m)
    (hd : ∀ a, (B * ρ (inl a) * B⁻¹).val = diagonal ![(ξ a : ℂ), (χ a : ℂ)]) :
    IsCyclic A ∧ Fintype.card A ∣ m ^ 2 - 1 ∧ ¬ Fintype.card A ∣ m - 1 ∧
      orderOf (φ t) = 2 := by
  have hi : Function.Injective χ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro a ha
    change χ a = 1 at ha
    apply hf
    have e : B * ρ (inl a) * B⁻¹ = 1 := by
      apply Units.ext
      rw [hd, (hpow a).2, ha, one_pow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonal, Matrix.one_apply]
    exact mul_left_cancel (a := B) (by simpa [mul_assoc] using congrArg (· * B) e)
  have hc := isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp χ)
    (Units.val_injective.comp hi)
  have h2 (a : A) : a ^ (m ^ 2) = a := by
    apply hi
    rw [map_pow, sq, pow_mul, ← (hpow a).2, ← (hpow a).1]
  refine ⟨hc, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
    rw [← Nat.card_eq_fintype_card, ← ha]
    exact (fixed_iff (by positivity) a).mp (h2 a)
  · intro h
    apply hne
    exact MonoidHom.ext fun a => by rw [(hpow a).2, ← map_pow, fixed_of_dvd hm h]
  · apply orderOf_eq_prime
    · ext a
      change ((φ t)^2) a = a
      rw [sq, MulAut.mul_apply, hφ, hφ, ← pow_mul, ← sq, h2]
    · intro h
      apply hne
      exact MonoidHom.ext fun a => by rw [(hpow a).2, ← map_pow, ← hφ, h]; rfl

def swap : GL2 where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

def diagRep (χ : A →* ℂ) (σ : MulAut A) : A →* GL2 :=
  MonoidHom.toHomUnits {
    toFun := fun a => diagonal ![χ a, χ (σ a)]
    map_one' := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonal, Matrix.one_apply]
    map_mul' := by
      intro x y
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      fin_cases i <;> simp }

lemma swap_diag (χ : A →* ℂ) (σ : MulAut A) (hσ : ∀ a, σ (σ a) = a) (a : A) :
    diagRep χ σ (σ a) = MulAut.conj swap (diagRep χ σ a) := by
  rw [MulAut.conj_apply, eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  change diagonal ![χ (σ a), χ (σ (σ a))] * swap.val =
    swap.val * diagonal ![χ a, χ (σ a)]
  rw [hσ]
  ext i j
  rw [diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [swap]

-- The pairs of automorphisms intertwined by f form a subgroup.
lemma equivariant {H : Type} [Group H] (f : A →* H)
    (σ : MulAut A) (τ : MulAut H) (h : ∀ a, f (σ a) = τ (f a)) (n : ℤ) :
    ∀ a, f ((σ ^ n) a) = (τ ^ n) (f a) := by
  let S : Subgroup (MulAut A × MulAut H) := {
    carrier := {x | ∀ a, f (x.1 a) = x.2 (f a)}
    one_mem' := fun _ => rfl
    mul_mem' := by
      intro x y hx hy a
      change f (x.1 (y.1 a)) = x.2 (y.2 (f a))
      rw [hx, hy]
    inv_mem' := by
      intro x hx a
      change f (x.1⁻¹ a) = x.2⁻¹ (f a)
      apply x.2.injective
      rw [← hx, MulAut.apply_inv_self, MulAut.apply_inv_self] }
  have e := S.zpow_mem (show (σ, τ) ∈ S from h) n
  exact e

lemma noLine (v : V) (hv : v ≠ 0) (x y : ℂ) (hne : x ≠ y)
    (hs : ∃ b : ℂ, swap.val *ᵥ v = b • v)
    (hd : ∃ c : ℂ, diagonal ![x, y] *ᵥ v = c • v) : False := by
  obtain ⟨b, hb⟩ := hs
  obtain ⟨c, hc⟩ := hd
  have h0 := congrFun hb 0
  have h1 := congrFun hb 1
  have d0 := congrFun hc 0
  have d1 := congrFun hc 1
  simp [mulVec_fin_two, swap, diagonal] at h0 h1 d0 d1
  change v 1 = b * v 0 at h0
  change v 0 = b * v 1 at h1
  have hn0 : v 0 ≠ 0 := by
    intro e
    have f : v 1 = 0 := by simpa [e] using h0
    exact hv (by funext i; fin_cases i <;> simp [e, f])
  have hn1 : v 1 ≠ 0 := fun e => hn0 (by simpa [e] using h1)
  exact hne ((d0.resolve_right hn0).trans (d1.resolve_right hn1).symm)

lemma construct (χ : A →* ℂ) (hi : Function.Injective χ)
    (σ : MulAut A) (hs : ∀ a, σ (σ a) = a) (hn : ∃ a, σ a ≠ a) :
    ∃ ρ : SemidirectProduct A (Multiplicative ℤ) (zpowersHom _ σ) →* GL2,
      IsIrrep2 ρ ∧ (∀ a, ρ (inl a) = 1 → a = 1) := by
  let F := diagRep χ σ
  let R := zpowersHom GL2 swap
  have h (g : Multiplicative ℤ) :
      F.comp ((zpowersHom _ σ g).toMonoidHom) =
        (MulAut.conj (R g)).toMonoidHom.comp F := by
    apply MonoidHom.ext
    intro a
    dsimp only [R, zpowersHom_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [map_zpow]
    exact equivariant F σ _ (swap_diag χ σ hs) _ a
  refine ⟨lift F R h, ?_, ?_⟩
  · intro v hv he
    obtain ⟨a, ha⟩ := hn
    apply noLine v hv (χ a) (χ (σ a)) (hi.ne ha.symm)
    · have e := he (inr (Multiplicative.ofAdd 1))
      rw [lift_inr] at e
      simpa only [R, zpowersHom_apply, show Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) = 1 from rfl, zpow_one] using e
    · have e := he (inl a)
      rw [lift_inl] at e
      exact e
  · intro a e
    rw [lift_inl] at e
    apply hi
    have hh := congrArg (fun M : GL2 => M.val 0 0) e
    change diagonal ![χ a, χ (σ a)] 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at hh
    simpa using hh

open Multiplicative

lemma converse {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (h2 : d ∣ m ^ 2 - 1) (h1 : ¬ d ∣ m - 1) :
    ∃ (φ : Multiplicative ℤ →* MulAut (Multiplicative (ZMod d)))
      (ρ : SemidirectProduct (Multiplicative (ZMod d)) (Multiplicative ℤ) φ →* GL2),
      (∀ a, φ (ofAdd 1) a = a ^ m) ∧
      IsIrrep2 ρ ∧ (∀ a, ρ (inl a) = 1 → a = 1) := by
  haveI : NeZero d := ⟨hd.ne'⟩
  have card : Fintype.card (Multiplicative (ZMod d)) = d := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have hs : Function.Involutive (fun a : Multiplicative (ZMod d) => a ^ m) := by
    intro a
    dsimp
    rw [← pow_mul, ← sq]
    exact fixed_of_dvd (by positivity) (by rw [card]; exact h2) a
  let σ : MulAut (Multiplicative (ZMod d)) :=
    MulEquiv.mk (Function.Involutive.toPerm _ hs) (fun a b => mul_pow a b m)
  have hn : ∃ a, σ a ≠ a := by
    obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Multiplicative (ZMod d))
    rw [Nat.card_eq_fintype_card, card] at ha
    exact ⟨a, fun h => h1 (ha ▸ (fixed_iff hm a).mp h)⟩
  have hi : Function.Injective (ZMod.stdAddChar (N := d)).toMonoidHom :=
    fun _ _ h => toAdd.injective (ZMod.injective_stdAddChar h)
  obtain ⟨ρ, hir, hf⟩ := construct _ hi σ hs hn
  refine ⟨_, ρ, fun a => ?_, hir, hf⟩
  rw [zpowersHom_apply, show toAdd (ofAdd (1 : ℤ)) = 1 from rfl, zpow_one]
  rfl

lemma intGen (g : Multiplicative ℤ) : ∃ n : ℤ, ofAdd (1 : ℤ) ^ n = g := by
  exact ⟨toAdd g, by rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]; rfl⟩

lemma modGen {k : ℕ} [NeZero k] (g : Multiplicative (ZMod k)) :
    ∃ n : ℤ, ofAdd (1 : ZMod k) ^ n = g := by
  refine ⟨(toAdd g).val, ?_⟩
  rw [zpow_natCast, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

end
end FrobeniusPair

open FrobeniusPair Multiplicative

-- Problem: mo-357042
-- Credit: @apullin (the owner of the agent is credited as the solver)
theorem OMA.solution : type_of% @OMA.S_mo_357042.main := by
  intro p k hp hk
  have hm := pow_pos hp.pos k
  have hsq : (p ^ k) ^ 2 = p ^ (2 * k) := by rw [← pow_mul, mul_comm k]
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ φ hφ ρ hir hf
    obtain ⟨B, ξ, χ, hn, he, hd⟩ := pair _ intGen _ hφ ρ hir
    obtain ⟨hc, h2, h1, _⟩ := consequences _ hm hφ ρ hf B ξ χ hn he hd
    rw [hsq] at h2
    exact ⟨⟨B, ξ, χ, hn, he, hd⟩, hc, h2, h1, tame hp (by omega) h2⟩
  · intro A _ _ φ hφ ρ hir hf
    haveI : NeZero k := ⟨hk.ne'⟩
    obtain ⟨B, ξ, χ, hn, he, hd⟩ := pair _ modGen _ hφ ρ hir
    obtain ⟨hc, h2, h1, ho⟩ := consequences _ hp.pos hφ ρ hf B ξ χ hn he hd
    refine ⟨hc, ?_, h2, h1, h2.trans (Nat.pow_sub_one_dvd_pow_sub_one p (dvd_mul_right _ k)),
      tame hp (by decide) h2⟩
    rw [even_iff_two_dvd, ← ho, orderOf_dvd_iff_pow_eq_one, ← map_pow,
      ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
    exact map_one φ
  · intro d hd h2 h1
    rw [← hsq] at h2
    exact converse hd hm h2 h1

