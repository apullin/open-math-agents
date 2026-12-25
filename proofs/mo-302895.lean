import OMAStatements.S_mo_302895

-- Problem: mo-302895
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_302895

namespace InertiaSum

variable {Θ S : Type*} [AddCommGroup Θ] [AddCommMonoid S]
    (A : ConnectedSumAction Θ S)

theorem sum_le (x y : S) :
    inertiaGroup A x ⊔ inertiaGroup A y ≤ inertiaGroup A (x + y) := by
  apply sup_le
  · intro s hs
    change A.act s x = x at hs
    change A.act s (x + y) = x + y
    rw [A.act_add_left, hs]
  · intro s hs
    change A.act s y = y at hs
    change A.act s (x + y) = x + y
    rw [A.act_add_right, hs]

theorem orbit_map (m : S) (H : AddSubgroup Θ) (h : H ≤ inertiaGroup A m) :
    ∃ f : (Θ ⧸ H) → {x : S // ∃ s : Θ, A.act s m = x},
      Function.Surjective f ∧ ∀ (t : Θ) (q : Θ ⧸ H),
        (f (QuotientAddGroup.mk t + q)).val = A.act t (f q).val := by
  letI : AddAction Θ S := { vadd := A.act, zero_vadd := A.zero_act, add_vadd := A.add_act }
  -- Pass from the smaller subgroup to the full stabilizer, then to the orbit.
  let π := QuotientAddGroup.map H (inertiaGroup A m) (AddMonoidHom.id Θ) h
  let e := (AddAction.orbitEquivQuotientStabilizer Θ m).symm
  refine ⟨fun q => e (π q), ?_, ?_⟩
  · rintro ⟨x, s, rfl⟩
    exact ⟨QuotientAddGroup.mk s,
      Subtype.ext (AddAction.orbitEquivQuotientStabilizer_symm_apply Θ m s)⟩
  · intro t q
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact A.add_act t s m

theorem orbit_dvd (m : S) (H : AddSubgroup Θ) (h : H ≤ inertiaGroup A m) :
    Nat.card {x : S // ∃ s : Θ, A.act s m = x} ∣ Nat.card (Θ ⧸ H) := by
  letI : AddAction Θ S := { vadd := A.act, zero_vadd := A.zero_act, add_vadd := A.add_act }
  have hc : Nat.card {x : S // ∃ s : Θ, A.act s m = x} = (inertiaGroup A m).index :=
    Nat.card_congr (AddAction.orbitEquivQuotientStabilizer Θ m)
  rw [hc, ← AddSubgroup.index_eq_card]
  exact AddSubgroup.index_dvd_of_le h

-- Addition in this monoid is multiplication of residues.
def signs : ConnectedSumAction (ZMod 2) (Additive (ZMod 8)) where
  act t x := if t = 0 then x else Additive.ofMul (-x.toMul)
  zero_act := by intro x; simp
  add_act := by decide
  act_add_left := by decide
  act_add_right := by decide

-- The nonzero sign moves 2 but fixes the product 4.
theorem strict_pair :
    let x := Additive.ofMul (2 : ZMod 8)
    inertiaGroup signs x ⊔ inertiaGroup signs x < inertiaGroup signs (x + x) := by
  intro x
  refine lt_of_le_not_ge (sum_le signs x x) ?_
  rw [sup_idem]
  intro h
  have h4 : (1 : ZMod 2) ∈ inertiaGroup signs (x + x) := by
    change signs.act 1 (x + x) = x + x
    decide
  have h2 : signs.act 1 x = x := h h4
  exact (by decide : signs.act 1 x ≠ x) h2

end InertiaSum

open InertiaSum

theorem OMA.solution : type_of% @OMA.S_mo_302895.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Θ S _ _ A x y
    exact sum_le A x y
  · intro Θ S _ _ A x y
    exact orbit_map A (x + y) _ (sum_le A x y)
  · intro Θ S _ _ _ A x y
    exact orbit_dvd A (x + y) _ (sum_le A x y)
  · exact ⟨Additive (ZMod 8), inferInstance, signs, Additive.ofMul 2, Additive.ofMul 2,
      strict_pair⟩
