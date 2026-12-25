import OMAStatements.S_mo_122026

-- Problem: mo-122026
-- Credit: @apullin

open OMA.S_mo_122026

private theorem quotient_criterion {G : Type} [Group G] (H N : Subgroup G) [N.Normal] :
    let π : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
    (Function.Surjective π ↔ ∀ g : G, ∃ h : G, h ∈ H ∧ g⁻¹ * h ∈ N) ∧
    (Function.Injective π ↔ ∀ g : G, g ∈ H → g ∈ N → g = 1) ∧
    (Function.Bijective π ↔ ∀ g : G, ∃! h : G, h ∈ H ∧ g⁻¹ * h ∈ N) := by
  intro π
  have fiber (g : G) (h : H) : π h = (g : G ⧸ N) ↔ g⁻¹ * h.val ∈ N :=
    eq_comm.trans QuotientGroup.eq
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hs g
      obtain ⟨h, hh⟩ := hs (g : G ⧸ N)
      exact ⟨h.val, h.property, (fiber g h).mp hh⟩
    · intro hs q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨h, hH, hN⟩ := hs g
      exact ⟨⟨h, hH⟩, (fiber g ⟨h, hH⟩).mpr hN⟩
  · rw [injective_iff_map_eq_one]
    constructor
    · intro hi g hH hN
      exact congrArg Subtype.val (hi ⟨g, hH⟩ ((QuotientGroup.eq_one_iff g).mpr hN))
    · intro hi g hg
      exact Subtype.ext (hi g.val g.property ((QuotientGroup.eq_one_iff g.val).mp hg))
  · rw [Function.bijective_iff_existsUnique]
    constructor
    · intro hb g
      obtain ⟨h, hh, hu⟩ := hb (g : G ⧸ N)
      refine ⟨h.val, ⟨h.property, (fiber g h).mp hh⟩, ?_⟩
      rintro k ⟨kH, kN⟩
      exact congrArg Subtype.val (hu ⟨k, kH⟩ ((fiber g ⟨k, kH⟩).mpr kN))
    · intro hb q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨h, ⟨hH, hN⟩, hu⟩ := hb g
      refine ⟨⟨h, hH⟩, (fiber g ⟨h, hH⟩).mpr hN, ?_⟩
      intro k hk
      exact Subtype.ext (hu k.val ⟨k.property, (fiber g k).mp hk⟩)

private theorem plane_rigidity (f : ℝ × ℝ → ℝ × ℝ) (a b : ℝ × ℝ)
    (hf : IsEuclidIsom f) (h0 : f (0, 0) = (0, 0)) (ha : f a = a) (hb : f b = b)
    (hd : a.1 * b.2 - a.2 * b.1 ≠ 0) (p : ℝ × ℝ) : f p = p := by
  have dot (z : ℝ × ℝ) (hz : f z = z) :
      ((f p).1 - p.1) * z.1 + ((f p).2 - p.2) * z.2 = 0 := by
    have h := hf p z
    have h' := hf p (0, 0)
    rw [hz] at h
    rw [h0] at h'
    dsimp only at h'
    linear_combination (h' - h) / 2
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((f p).1 - p.1) * (a.1 * b.2 - a.2 * b.1) = 0 by
      linear_combination b.2 * dot a ha - a.2 * dot b hb)).resolve_right hd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((f p).2 - p.2) * (a.1 * b.2 - a.2 * b.1) = 0 by
      linear_combination a.1 * dot b hb - b.1 * dot a ha)).resolve_right hd

private theorem shift_obstruction (ψ : ℝ × ℝ → ℝ × ℝ) (hf : IsEuclidIsom ψ)
    (hs : ∀ n : ℤ, ψ (1 / 2, (n : ℝ)) = (1 / 2, (n : ℝ) + 1)) :
    ψ (0, 0) ≠ (0, 0) := by
  intro h0
  have h := hf (1 / 2, ((0 : ℤ) : ℝ)) (0, 0)
  rw [hs 0, h0] at h
  norm_num at h

theorem OMA.solution : type_of% @OMA.S_mo_122026.main := by
  refine ⟨?_, plane_rigidity, shift_obstruction⟩
  intro G X _ _ x₀ Z
  exact quotient_criterion (baseStab G X x₀ Z) (ptStab G X Z)
