import OMAStatements.S_mo_238499

-- Problem: mo-238499
-- Credit: @apullin

open OMA.S_mo_238499

theorem OMA.solution : type_of% @OMA.S_mo_238499.main := by
  constructor
  · intro KZ KX KE KXt KE' _ _ _ _ _ pStar jLower qStar iLower eSplit hq_sec hsurj hexact
    -- Restrict to pairs whose exceptional component has first coordinate zero.
    let F : KX × KE' →+ KXt :=
      pStar.coprod (iLower.comp (eSplit.symm.toAddMonoidHom.comp (AddMonoidHom.inr KZ KE')))
    refine ⟨(AddEquiv.ofBijective F ⟨?_, ?_⟩).symm⟩
    · apply (injective_iff_map_eq_zero F).2
      rintro ⟨x,t⟩ h
      obtain ⟨z, rfl, hz⟩ := (hexact x (eSplit.symm (0, t))).mp h
      have hzt := congrArg eSplit hz
      simp [hq_sec] at hzt
      simp [hzt.1, ← hzt.2]
    · intro y
      obtain ⟨x, e, rfl⟩ := hsurj y
      let z := (eSplit e).1
      let t := (eSplit e).2
      have he : qStar z + eSplit.symm (0, t) = e := by
        apply eSplit.injective
        simp [hq_sec, z, t]
      -- Transfer the first coordinate of e to the X summand.
      have hj : pStar (jLower z) = iLower (qStar z) := by
        have h := (hexact (jLower z) (-qStar z)).mpr ⟨z, rfl, rfl⟩
        rwa [map_neg, ← sub_eq_add_neg, sub_eq_zero] at h
      refine ⟨(x + jLower z, t), ?_⟩
      change pStar (x + jLower z) + iLower (eSplit.symm (0, t)) = _
      rw [map_add, hj, add_assoc, ← map_add, he]
  · rintro (_ | n) hr
    · omega
    constructor
    · intro f g
      simp [aug, truncMul, Fin.sum_univ_succ]
    · exact ⟨{ (Fin.consEquiv (n := n) (fun _ => ℤ)).symm with
                map_add' := fun _ _ => rfl }⟩
