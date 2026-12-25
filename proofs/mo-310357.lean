import OMAStatements.S_mo_310357

-- Problem: mo-310357
-- Credit: @apullin

namespace OrbitAverage

variable (k G : Type) {V : Type} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V]

noncomputable def avg (v : V) : V :=
  (Fintype.card G : k)⁻¹ • ∑ g : G, g • v

theorem fixed (v : V) (h : G) : h • avg k G v = avg k G v := by
  unfold avg
  rw [smul_comm h, Finset.smul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => (mul_smul h g v).symm

variable {k G}

theorem normalize (hG : (Fintype.card G : k) ≠ 0) (v : V) :
    (Fintype.card G : k)⁻¹ • (∑ _ : G, v) = v := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
    inv_smul_smul₀ hG]

theorem map_avg (d : V →ₗ[k] V) (hd : ∀ (g : G) v, d (g • v) = g • d v) (v : V) :
    d (avg k G v) = avg k G (d v) := by
  simp only [avg, map_smul, map_sum, hd]

end OrbitAverage

open OrbitAverage

theorem OMA.solution : type_of% @OMA.S_mo_310357.main := by
  intro k G V _ _ _ _ _ _ _ d hG _ hd
  constructor
  · rintro v hv ⟨u, hu⟩
    refine ⟨avg k G u, fixed k G u, ?_⟩
    rw [map_avg d hd, hu]
    simp only [avg, hv, OrbitAverage.normalize hG]
  · intro v hv h
    refine ⟨avg k G v, fixed k G v, ?_, ?_⟩
    · rw [map_avg d hd, hv]
      simp [avg]
    · choose u hu using h
      -- Negate the averaged primitives to get v minus its average.
      refine ⟨-((Fintype.card G : k)⁻¹ • ∑ g : G, u g), ?_⟩
      simp only [map_neg, map_smul, map_sum, ← hu, Finset.sum_sub_distrib,
        smul_sub, OrbitAverage.normalize hG, neg_sub, avg]
