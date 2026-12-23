import OMAStatements.S_mo_469182

-- Problem: mo-469182
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_469182

namespace SLFive
abbrev F := ZMod 5
abbrev P := SL25 ⧸ Subgroup.center SL25
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- The determinant has four fibers, each the size of SL.
theorem card_sl : Nat.card SL25 = 120 := by
  let d : Matrix.GeneralLinearGroup (Fin 2) F →* Fˣ := Matrix.GeneralLinearGroup.det
  let e : SL25 ≃ d.ker :=
    { toFun := fun g => ⟨Matrix.SpecialLinearGroup.toGL g, Units.ext g.2⟩
      invFun := fun g => ⟨g.1.val, congrArg Units.val (show d g.1 = 1 from g.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup d.ker
  rw [Matrix.card_GL_field (𝔽 := F) 2, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective d
    Matrix.GeneralLinearGroup.det_surjective).toEquiv, ← Nat.card_congr e, Nat.card_units,
    Nat.card_eq_fintype_card (α := F)] at h
  norm_num [Fin.prod_univ_two, F, ZMod.card] at h
  rw [Nat.card_eq_fintype_card]
  omega

theorem center_iff (g : SL25) :
    g ∈ Subgroup.center SL25 ↔ g = 1 ∨ g = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  have hn : Matrix.scalar (Fin 2) (-1 : F) = -1 := by decide
  constructor
  · rintro ⟨a, ha, e⟩
    rcases sq_eq_one_iff.mp ha with rfl | rfl
    · left; exact Subtype.ext (by simpa using e.symm)
    · right; exact Subtype.ext (e.symm.trans hn)
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by simp, hn⟩

theorem card_center : Nat.card (Subgroup.center SL25) = 2 := by
  have e : (Subgroup.center SL25 : Set SL25) = {1, -1} := by
    ext g
    exact center_iff g
  change Nat.card (↥(Subgroup.center SL25 : Set SL25)) = 2
  rw [e, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]

theorem perfect : commutator SL25 = ⊤ :=
  Matrix.SL2.commutator_eq_top (a := (2 : F)) (by decide) (by decide)

theorem simple : IsSimpleGroup P :=
  Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' (F := F) ⟨2, by decide, by decide⟩

theorem card_p : Nat.card P = 60 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center SL25)
  rw [card_sl, card_center] at h
  change 120 = Nat.card P * 2 at h
  omega

theorem not_simple : ¬ IsSimpleGroup SL25 := by
  intro hs
  have h := card_center
  rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center SL25) inferInstance with e | e
  · rw [e, Subgroup.card_bot] at h
    contradiction
  · rw [e, Subgroup.card_top, card_sl] at h
    contradiction

-- The kernel of the coset action is the normal core. The image has index two in S₅.
theorem iso_of_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 60) (H : Subgroup G) (hH : H.index = 5) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have hcore : H.normalCore = ⊥ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (H := H.normalCore) inferInstance with h | h
    · exact h
    · have ht := H.normalCore_le
      rw [h, top_le_iff] at ht
      have := Subgroup.index_eq_one.mpr ht
      omega
  rw [Subgroup.normalCore_eq_ker, MonoidHom.ker_eq_bot_iff] at hcore
  rw [Subgroup.index_eq_card] at hH
  let e := (Finite.equivFinOfCardEq hH).permCongrHom
  let f := e.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))
  have hf : Function.Injective f := e.injective.comp hcore
  let a : G ≃* f.range := MonoidHom.ofInjective hf
  have hr : Nat.card f.range = 60 := (Nat.card_congr a.toEquiv).symm.trans hG
  have hi := f.range.index_mul_card
  rw [hr, Nat.card_perm, Nat.card_fin, show Nat.factorial 5 = 120 by decide] at hi
  have he : f.range = alternatingGroup (Fin 5) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by omega)
  exact ⟨a.trans (MulEquiv.subgroupCongr he)⟩

-- The normalizer contains both the four group and a subgroup of order three.
-- Its index divides five, and simplicity rules out index one.
theorem normalizer_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 60) (V : Subgroup G) (hv : Nat.card V = 4)
    (t : G) (ht : t ∈ Subgroup.normalizer (V : Set G)) (ho : orderOf t = 3) :
    (Subgroup.normalizer (V : Set G)).index = 5 := by
  let H := Subgroup.normalizer (V : Set G)
  have h4 : 4 ∣ Nat.card H := hv ▸ Subgroup.card_dvd_of_le (Subgroup.le_normalizer (H := V))
  have h3 := orderOf_dvd_natCard (⟨t, ht⟩ : H)
  rw [← Subgroup.orderOf_coe, show (⟨t, ht⟩ : H).val = t from rfl, ho] at h3
  have h12 : 12 ∣ Nat.card H :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 4) h3 h4
  have hi : H.index ∣ 5 := by
    obtain ⟨k, hk⟩ := h12
    have h := H.index_mul_card
    rw [hk, hG, mul_left_comm] at h
    exact ⟨k, by omega⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hi with hi | hi
  · have hn : V.Normal := Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp hi)
    rcases hn.eq_bot_or_eq_top with h | h
    · rw [h, Subgroup.card_bot] at hv
      contradiction
    · rw [h, Subgroup.card_top, hG] at hv
      contradiction
  · exact hi

-- Three involutions with xy = z, cycled by conjugation by t.
theorem klein {G : Type} [Group G] [Finite G] (x y z t : G)
    (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1)
    (hxy : x * y = z) (nx : x ≠ 1) (ny : y ≠ 1) (nz : z ≠ 1)
    (tx : t * x = y * t) (ty : t * y = z * t) (tz : t * z = x * t) :
    ∃ V : Subgroup G, Nat.card V = 4 ∧ t ∈ Subgroup.normalizer (V : Set G) := by
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have iy : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have iz : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz
  have hyx : y * x = z := by rw [← iz, ← hxy, mul_inv_rev, ix, iy]
  have hxz : x * z = y := by rw [← hxy, ← mul_assoc, hx, one_mul]
  have hyz : y * z = x := by rw [← hyx, ← mul_assoc, hy, one_mul]
  have hzx : z * x = y := by rw [← hyx, mul_assoc, hx, mul_one]
  have hzy : z * y = x := by rw [← hxy, mul_assoc, hy, mul_one]
  let V : Subgroup G :=
    { carrier := {1, x, y, z}
      one_mem' := by simp
      mul_mem' := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp [hx, hy, hz, hxy, hyx, hxz, hyz, hzx, hzy]
      inv_mem' := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro a (rfl | rfl | rfl | rfl) <;> simp [ix, iy, iz] }
  refine ⟨V, ?_, ?_⟩
  · change Nat.card (↥({1, x, y, z} : Set G)) = 4
    have dxy : x ≠ y := by grind
    have dxz : x ≠ z := by grind
    have dyz : y ≠ z := by grind
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp [Ne.symm nx, Ne.symm ny, Ne.symm nz]),
      Set.ncard_insert_of_notMem (by simp [dxy, dxz]), Set.ncard_pair dyz]
  · apply Subgroup.mem_normalizer_fintype
    change ∀ a, a ∈ ({1, x, y, z} : Set G) → t * a * t⁻¹ ∈ ({1, x, y, z} : Set G)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a (rfl | rfl | rfl | rfl) <;> simp [tx, ty, tz]

-- Lift the three involutions to quaternion units in SL and the cycle to T.
def X : SL25 := ⟨!![2, 0; 0, 3], by rw [Matrix.det_fin_two_of]; decide⟩
def Y : SL25 := ⟨!![0, 1; 4, 0], by rw [Matrix.det_fin_two_of]; decide⟩
def Z : SL25 := ⟨!![0, 2; 2, 0], by rw [Matrix.det_fin_two_of]; decide⟩
def T : SL25 := ⟨!![1, 1; 2, 3], by rw [Matrix.det_fin_two_of]; decide⟩

abbrev q : SL25 →* P := QuotientGroup.mk' (Subgroup.center SL25)

theorem nontriv_image (a : SL25) (h : ¬ (a = 1 ∨ a = -1)) : q a ≠ 1 := by
  rwa [Ne, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, center_iff]

theorem involution_image (a : SL25) (h : a * a = -1) : q a * q a = 1 := by
  rw [← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, center_iff]
  exact Or.inr h

theorem cycle_order : orderOf (q T) = 3 := by
  apply orderOf_eq_prime
  · rw [← map_pow, show T ^ 3 = 1 by decide, map_one]
  · exact nontriv_image T (by decide)

theorem exists_klein :
    ∃ V : Subgroup P, Nat.card V = 4 ∧ q T ∈ Subgroup.normalizer (V : Set P) := by
  refine klein (q X) (q Y) (q Z) (q T) (involution_image X (by decide))
    (involution_image Y (by decide)) (involution_image Z (by decide)) ?_
    (nontriv_image X (by decide)) (nontriv_image Y (by decide)) (nontriv_image Z (by decide))
    ?_ ?_ ?_
  · rw [← map_mul, show X * Y = Z by decide]
  · rw [← map_mul, ← map_mul, show T * X = Y * T by decide]
  · rw [← map_mul, ← map_mul, show T * Y = Z * T by decide]
  · rw [← map_mul, ← map_mul, show T * Z = X * T by decide]

theorem iso : Nonempty (P ≃* alternatingGroup (Fin 5)) := by
  letI : IsSimpleGroup P := simple
  obtain ⟨V, hv, ht⟩ := exists_klein
  exact iso_of_index card_p _ (normalizer_index card_p V hv (q T) ht cycle_order)

end SLFive

open SLFive in
theorem OMA.solution : type_of% @OMA.S_mo_469182.main := by
  exact ⟨card_sl, perfect, not_simple, center_iff, card_center, iso, simple⟩
