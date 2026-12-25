import OMAStatements.S_mo_215425

-- Problem: mo-215425
-- Credit: @apullin

open OMA.S_mo_215425 Module

namespace TwistRank

variable {V : Type} [AddCommGroup V] [Module ℚ V] {a b : V →ₗ[ℚ] V} {x : V}

theorem mem_pos : x ∈ posEigenspace V a ↔ a x = x := by
  simp [posEigenspace, sub_eq_zero]

theorem mem_neg : x ∈ negEigenspace V a ↔ a x = -x := by
  simp [negEigenspace, eq_neg_iff_add_eq_zero]

theorem eig_disjoint (a : V →ₗ[ℚ] V) :
    Disjoint (posEigenspace V a) (negEigenspace V a) := by
  rw [Submodule.disjoint_def]
  intro x hp hn
  have h : x = -x := (mem_pos.mp hp).symm.trans (mem_neg.mp hn)
  calc
    x = (1/2 : ℚ) • (x + x) := by module
    _ = 0 := by rw [show x + x = 0 by exact eq_neg_iff_add_eq_zero.mp h, smul_zero]

-- Split inside W using half the sum of the two eigenvectors x + a x and x - a x.
theorem split_sup (ha : Function.Involutive a) (W : Submodule ℚ V)
    (hW : ∀ x ∈ W, a x ∈ W) :
    (W ⊓ posEigenspace V a) ⊔ (W ⊓ negEigenspace V a) = W := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  intro x hx
  have hp : x + a x ∈ W ⊓ posEigenspace V a :=
    ⟨W.add_mem hx (hW x hx), mem_pos.mpr (by rw [map_add, ha x, add_comm])⟩
  have hn : x - a x ∈ W ⊓ negEigenspace V a :=
    ⟨W.sub_mem hx (hW x hx), mem_neg.mpr (by rw [map_sub, ha x, neg_sub])⟩
  have hs := Submodule.add_mem_sup hp hn
  rw [show x = (1/2 : ℚ) • ((x + a x) + (x - a x)) by module]
  exact Submodule.smul_mem _ _ hs

variable [FiniteDimensional ℚ V]

theorem split_rank (ha : Function.Involutive a) (W : Submodule ℚ V)
    (hW : ∀ x ∈ W, a x ∈ W) :
    finrank ℚ W = finrank ℚ (W ⊓ posEigenspace V a : Submodule ℚ V) +
      finrank ℚ (W ⊓ negEigenspace V a : Submodule ℚ V) := by
  have hd : Disjoint (W ⊓ posEigenspace V a) (W ⊓ negEigenspace V a) :=
    (eig_disjoint a).mono inf_le_right inf_le_right
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, split_sup ha W hW,
    hd.eq_bot, finrank_bot, add_zero]

theorem split_space (ha : Function.Involutive a) :
    IsCompl (posEigenspace V a) (negEigenspace V a) ∧
    finrank ℚ V = finrank ℚ (posEigenspace V a) + finrank ℚ (negEigenspace V a) := by
  have hc : IsCompl (posEigenspace V a) (negEigenspace V a) := by
    refine ⟨eig_disjoint a, codisjoint_iff.mpr ?_⟩
    simpa using split_sup ha ⊤ (by simp)
  exact ⟨hc, (Submodule.finrank_add_eq_of_isCompl hc).symm⟩

theorem mem_product (ha : Function.Involutive a) :
    x ∈ posEigenspace V (a.comp b) ↔ a x = b x := by
  rw [mem_pos, LinearMap.comp_apply]
  constructor
  · intro h
    rw [← ha (b x), h]
  · intro h
    rw [← h, ha x]

-- On the product fixed space the maps agree, so only equal signs occur.
theorem rank_product (ha : Function.Involutive a) (hb : Function.Involutive b)
    (hc : Function.Commute a b) :
    finrank ℚ (posEigenspace V (a.comp b)) =
      finrank ℚ (posEigenspace V a ⊓ posEigenspace V b : Submodule ℚ V) +
      finrank ℚ (negEigenspace V a ⊓ negEigenspace V b : Submodule ℚ V) := by
  have hs := split_rank hb (posEigenspace V (a.comp b)) (by
    intro x hx
    rw [mem_product ha, hc x, (mem_product ha).mp hx])
  have hp : posEigenspace V (a.comp b) ⊓ posEigenspace V b =
      posEigenspace V a ⊓ posEigenspace V b := by
    ext x
    simp only [Submodule.mem_inf, mem_product ha, mem_pos]
    grind
  have hn : posEigenspace V (a.comp b) ⊓ negEigenspace V b =
      negEigenspace V a ⊓ negEigenspace V b := by
    ext x
    simp only [Submodule.mem_inf, mem_product ha, mem_neg]
    grind
  rwa [hp, hn] at hs

theorem rank_pos (hb : Function.Involutive b) (hc : Function.Commute a b) :
    finrank ℚ (posEigenspace V a) =
      finrank ℚ (posEigenspace V a ⊓ posEigenspace V b : Submodule ℚ V) +
      finrank ℚ (posEigenspace V a ⊓ negEigenspace V b : Submodule ℚ V) := by
  apply split_rank hb
  intro x hx
  rw [mem_pos, hc x, mem_pos.mp hx]

theorem rank_neg (hb : Function.Involutive b) (hc : Function.Commute a b) :
    finrank ℚ (negEigenspace V a) =
      finrank ℚ (negEigenspace V a ⊓ posEigenspace V b : Submodule ℚ V) +
      finrank ℚ (negEigenspace V a ⊓ negEigenspace V b : Submodule ℚ V) := by
  apply split_rank hb
  intro x hx
  rw [mem_neg, hc x, mem_neg.mp hx, map_neg]

end TwistRank

open TwistRank

theorem OMA.solution : type_of% @OMA.S_mo_215425.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ f s _ x y
    rw [mul_pow]
  · intro K _ f x
    simp
  · intro V _ _ _ a ha
    exact split_space (a := a) (fun x => LinearMap.congr_fun ha x)
  · intro V _ _ _ a b haa hbb hab
    have ha : Function.Involutive a := fun x => LinearMap.congr_fun haa x
    have hb : Function.Involutive b := fun x => LinearMap.congr_fun hbb x
    have hc : Function.Commute a b := fun x => LinearMap.congr_fun hab x
    have h₂ := rank_pos ha hc.symm
    rw [inf_comm (posEigenspace V b) (posEigenspace V a),
      inf_comm (posEigenspace V b) (negEigenspace V a)] at h₂
    dsimp only
    rw [(split_space ha).2, rank_pos hb hc, rank_neg hb hc, h₂, rank_product ha hb hc]
    constructor <;> omega
