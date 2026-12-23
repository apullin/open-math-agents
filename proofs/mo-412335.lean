import OMAStatements.S_mo_412335

-- Problem: mo-412335
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412335.main) := by ...). No sorry, no axiom, no native_decide.

-- Proof sketch (elementary lattice computation, n > 1):
-- * weight kills the image of principal, and any x with weight x = 0 equals
--   principal (x.1, x.2.2); hence classes agree iff weights agree.
-- * charts forces d.1 + d.2.1 = -n * p.2, so weight d = n * (d.2.2 - p.2) = n * (r.2 - p.2);
--   conversely a multiple of n gives explicit chart data.
-- * If an additive pull existed, the chart data (n,-1),(0,0),(n,0) for d = (n,0,0) gives
--   pull (cls (n,0,0)) = 1, while cls (n,0,0) = n • cls (1,0,0), so n divides 1: impossible.

open OMA.S_mo_412335 in
theorem OMA.solution : type_of% @OMA.S_mo_412335.main := by
  intro n hn
  have hmem : ∀ x : Divisors, x ∈ (principal n).range ↔ weight n x = 0 := by
    intro x
    constructor
    · rintro ⟨m, rfl⟩
      simp only [principal, weight, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      ring
    · intro h
      refine ⟨(x.1, x.2.2), ?_⟩
      simp only [principal, weight, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h ⊢
      ext <;> simp <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d e
    simp only [cls, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, hmem, map_add, map_neg]
    omega
  · intro d
    constructor
    · rintro ⟨p, q, r, h1, h2, h3, h4, h5, h6⟩
      refine ⟨d.2.2 - p.2, ?_⟩
      simp only [weight, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← h1, ← h2]
      ring
    · rintro ⟨k, hk⟩
      simp only [weight, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hk
      refine ⟨(d.1, d.2.2 - k), (-d.2.1 - n * d.2.2, d.2.2), (d.1, d.2.2), ?_⟩
      unfold charts
      refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
      · simp only [mul_sub]
        omega
      · ring
  · rintro d p q r ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [weight, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [h5, ← h1, ← h2]
    ring
  · rintro ⟨pull, hpull⟩
    have hc : charts n (n, 0, 0) (n, -1) (0, 0) (n, 0) := by
      unfold charts
      refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩ <;> ring
    have h := hpull _ _ _ _ hc
    have h2 : cls n (n, 0, 0) = n • cls n (1, 0, 0) := by
      rw [← map_zsmul]
      congr 1
      simp
    rw [h2, map_zsmul, smul_eq_mul] at h
    have hd : n ∣ 1 := ⟨_, by simpa using h.symm⟩
    have := Int.le_of_dvd one_pos hd
    omega
