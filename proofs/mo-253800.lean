import OMAStatements.S_mo_253800

-- Problem: mo-253800
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253800.main) := by ...). No sorry, no axiom, no native_decide.

-- Proof sketch (elementary lattice argument, no external source needed):
-- * L_+ ∩ L_- = 0: σ x = x and σ x = -x give 2 • x = 0, hence x = 0 (no 2-torsion).
-- * 2 • x = (x + σ x) + (x - σ x) with x + σ x ∈ L_+ and x - σ x ∈ L_-.
-- * Hence 2 • f x = lam • (x + σ x) + mu • (x - σ x) = (lam + mu) • x + (lam - mu) • σ x.
-- * If lam - mu = 2q + 1 were odd then lam + mu = 2p + 1 and
--   x + σ x = 2 • (f x - p • x - q • σ x) for every x, contradicting non-splitting.
-- * So lam - mu = 2b, lam + mu = 2(b + mu), and cancelling 2 (no 2-torsion) gives
--   f x = (b + mu) • x + b • σ x.

theorem OMA.solution : type_of% @OMA.S_mo_253800.main := by
  intro L _ σ hσ h2
  have hP : ∀ x : L, x + σ x ∈ OMA.S_mo_253800.plusSub σ := fun x => by
    show σ (x + σ x) = x + σ x
    rw [map_add, hσ, add_comm]
  have hM : ∀ x : L, x - σ x ∈ OMA.S_mo_253800.minusSub σ := fun x => by
    show σ (x - σ x) = -(x - σ x)
    rw [map_sub, hσ, neg_sub]
  refine ⟨fun x hp hm => h2 x ?_, fun x => ⟨hP x, hM x, by rw [two_zsmul]; abel⟩, ?_⟩
  · have hp' : σ x = x := hp
    have hm' : σ x = -x := hm
    have hx : x = -x := hp'.symm.trans hm'
    rw [two_zsmul]
    nth_rewrite 2 [hx]
    exact add_neg_cancel x
  · intro f lam mu hlam hmu
    have key : ∀ x : L, (2 : ℤ) • f x = (lam + mu) • x + (lam - mu) • σ x := by
      intro x
      calc (2 : ℤ) • f x = f ((2 : ℤ) • x) := (map_zsmul f 2 x).symm
        _ = f ((x + σ x) + (x - σ x)) := by rw [two_zsmul]; congr 1; abel
        _ = f (x + σ x) + f (x - σ x) := map_add f _ _
        _ = lam • (x + σ x) + mu • (x - σ x) := by rw [hlam _ (hP x), hmu _ (hM x)]
        _ = (lam + mu) • x + (lam - mu) • σ x := by module
    refine ⟨key, ?_⟩
    rintro ⟨x0, hx0⟩
    have heven : Even (lam - mu) := by
      by_contra hodd
      rw [Int.not_even_iff_odd] at hodd
      obtain ⟨q, hq⟩ := hodd
      obtain ⟨p, hp⟩ : Odd (lam + mu) := ⟨q + mu, by omega⟩
      apply hx0 (f x0 - p • x0 - q • σ x0)
      rw [smul_sub, smul_sub, key x0, hp, hq]
      module
    refine ⟨heven, ?_⟩
    obtain ⟨b, hb⟩ := heven
    refine ⟨b + mu, b, fun x => ?_⟩
    rw [← sub_eq_zero]
    apply h2
    rw [smul_sub, key x, show lam + mu = (b + mu) + (b + mu) by omega, hb]
    module
