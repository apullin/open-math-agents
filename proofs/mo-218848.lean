import OMAStatements.S_mo_218848

-- Problem: mo-218848
-- Credit: @apullin

open Polynomial OMA.S_mo_218848

private theorem slice_deriv {p : ℕ} {k : Type} [Field k] [CharP k p] (s : k) :
    derivative (X ^ p + C s * X : Polynomial k) = C s := by
  simp [derivative_X_pow, CharP.cast_eq_zero k p]

private theorem slice_count {p : ℕ} {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (s c : k) (hs : s ≠ 0) :
    {x : k × k | f k p x = (s, c)}.ncard = p := by
  let q : k[X] := X ^ p + C s * X - C c
  have hd : q.natDegree = p := by
    dsimp only [q]
    rw [natDegree_sub_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa [natDegree_C_mul hs] using hp.one_lt
  have hsep : q.Separable := by
    unfold Polynomial.Separable q
    rw [derivative_sub, slice_deriv, derivative_C, sub_zero]
    exact ⟨0, C s⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hs, map_one]⟩
  have he : {x : k × k | f k p x = (s, c)} = (fun t => (s, t)) '' q.rootSet k := by
    ext ⟨u, t⟩
    simp [f, mem_rootSet_of_ne hsep.ne_zero, q, sub_eq_zero]
    grind
  rw [he, Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    ← Set.fintypeCard_eq_ncard, card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _), hd]

private theorem slice_zero {p : ℕ} {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) : Function.Bijective (fun t : k => t ^ p) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact bijective_frobenius k p

private theorem slice_singleton {p : ℕ} {k : Type} [Field k]
    (hi : Function.Injective (fun t : k => t ^ p)) (t : k) :
    {x : k × k | f k p x = (0, t ^ p)} = {(0, t)} := by
  ext ⟨u, v⟩
  simp +contextual [f, and_congr_right_iff, show v ^ p = t ^ p ↔ v = t from hi.eq_iff]

theorem OMA.solution : type_of% @OMA.S_mo_218848.main := by
  intro p k _ _ _ hp
  have hb := slice_zero (k := k) hp
  refine ⟨slice_deriv, ?_, slice_count hp, ?_, ?_⟩
  · simpa [f] using hb
  · intro c
    obtain ⟨t, rfl⟩ := hb.surjective c
    exact Set.ncard_eq_one.mpr ⟨(0, t), slice_singleton hb.injective t⟩
  · simpa [zero_pow hp.ne_zero] using slice_singleton hb.injective (0 : k)
