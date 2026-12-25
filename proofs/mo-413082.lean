import OMAStatements.S_mo_413082

-- Problem: mo-413082
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413082.main) := by ...). No sorry, no axiom, no native_decide.

-- Elementary consequences of the Entov-Polterovich quasi-state axioms (normalization,
-- monotonicity, positive homogeneity, constant shift), superheavy-set rigidity, and the
-- standard dyadic homogenization estimate for a quasimorphism with defect D
-- (cf. Entov-Polterovich, Rigid subsets of symplectic manifolds, Compositio Math. 2009).

theorem OMA.solution : type_of% @OMA.S_mo_413082.main := by
  -- Part 1 helper: constants and Lipschitz stability for a quasi-state.
  have hconst : ∀ (X : Type) (ζ : (X → ℝ) → ℝ), OMA.S_mo_413082.isQuasiState ζ → ∀ c : ℝ, ζ (fun _ => c) = c := by
    intro X ζ hq c
    obtain ⟨_, _, hhom, hshift⟩ := hq
    have h0 : ζ (fun _ => (0 : ℝ)) = 0 := by
      have := hhom 0 (fun _ => (0 : ℝ)) le_rfl
      simpa using this
    have := hshift c (fun _ => (0 : ℝ))
    simpa [h0] using this
  have hlip : ∀ (X : Type) (ζ : (X → ℝ) → ℝ), OMA.S_mo_413082.isQuasiState ζ → ∀ (f g : X → ℝ) (ε : ℝ), 0 ≤ ε →
      (∀ x, |f x - g x| ≤ ε) → |ζ f - ζ g| ≤ ε := by
    intro X ζ hq f g ε _ hfg
    obtain ⟨_, hmono, _, hshift⟩ := hq
    have h1 : ζ f ≤ ζ g + ε := by
      rw [← hshift ε g]
      exact hmono _ _ (fun x => by have := abs_le.mp (hfg x); linarith [this.2])
    have h2 : ζ g ≤ ζ f + ε := by
      rw [← hshift ε f]
      exact hmono _ _ (fun x => by have := abs_le.mp (hfg x); linarith [this.1])
    rw [abs_le]
    constructor <;> linarith
  -- Superheavy: functions constant on K have zeta equal to that constant.
  have hsh : ∀ (X : Type) (ζ : (X → ℝ) → ℝ) (K : Set X), OMA.S_mo_413082.isSuperheavy ζ K →
      ∀ (f : X → ℝ) (c : ℝ), (∀ x ∈ K, f x = c) → ζ f = c := by
    intro X ζ K hK f c hf
    exact le_antisymm ((hK f c).1 (fun x hx => (hf x hx).le))
      ((hK f c).2 (fun x hx => (hf x hx).ge))
  refine ⟨fun X ζ hq => ⟨hconst X ζ hq, hlip X ζ hq⟩, ?_, ?_, ?_⟩
  · -- Part 2
    intro X ζ K1 K2 hq h1
    refine ⟨?_, ?_, ?_, hsh X ζ K1 h1⟩
    · by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have := (h1 (fun _ => (0 : ℝ)) (-1)).1 (by simp [hne])
      rw [hconst X ζ hq 0] at this
      linarith
    · intro hsub f c
      exact ⟨fun hf => (h1 f c).1 (fun x hx => hf x (hsub hx)),
        fun hf => (h1 f c).2 (fun x hx => hf x (hsub hx))⟩
    · intro h2
      classical
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hup : (1 : ℝ) ≤ ζ (fun x => if x ∈ K1 then (1 : ℝ) else 0) :=
        (h1 _ 1).2 (fun x hx => by simp [hx])
      have hlo : ζ (fun x => if x ∈ K1 then (1 : ℝ) else 0) ≤ 0 :=
        (h2 _ 0).1 (fun x hx => by
          have hx1 : x ∉ K1 := fun h => by
            have : x ∈ K1 ∩ K2 := ⟨h, hx⟩
            rw [hne] at this
            exact this
          simp [hx1])
      linarith
  · -- Part 3
    intro X ζ K f g hq hK hfg hA hB
    have e1 : ζ (fun x => f x - g x) = 0 := hsh X ζ K hK _ 0 (fun x hx => by simp [hfg x hx])
    have e2 : ζ (fun x => g x - f x) = 0 := hsh X ζ K hK _ 0 (fun x hx => by simp [hfg x hx])
    rw [e1] at hA
    rw [e2] at hB
    exact le_antisymm (by simpa using hA) (by simpa using hB)
  · -- Part 4: dyadic quasimorphism bounds
    intro μ D hD hμ n k
    have key : ∀ k : ℕ, |μ (2 ^ (k + 1) * n) / (2 : ℝ) ^ (k + 1) - μ (2 ^ k * n) / (2 : ℝ) ^ k| ≤
        D / (2 : ℝ) ^ (k + 1) := by
      intro k
      have h := hμ (2 ^ k * n) (2 ^ k * n)
      have e : 2 ^ k * n + 2 ^ k * n = 2 ^ (k + 1) * n := by ring
      rw [e] at h
      have hpos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      have hk : (0 : ℝ) < 2 ^ k := by positivity
      have : μ (2 ^ (k + 1) * n) / (2 : ℝ) ^ (k + 1) - μ (2 ^ k * n) / (2 : ℝ) ^ k =
          (μ (2 ^ (k + 1) * n) - μ (2 ^ k * n) - μ (2 ^ k * n)) / 2 ^ (k + 1) := by
        rw [pow_succ]; field_simp; ring
      rw [this, abs_div, abs_of_pos hpos]
      gcongr
    have tele : ∀ k : ℕ, |μ (2 ^ k * n) / (2 : ℝ) ^ k - μ n| ≤ D - D / 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc |μ (2 ^ (k + 1) * n) / (2 : ℝ) ^ (k + 1) - μ n|
            ≤ |μ (2 ^ (k + 1) * n) / (2 : ℝ) ^ (k + 1) - μ (2 ^ k * n) / (2 : ℝ) ^ k| +
              |μ (2 ^ k * n) / (2 : ℝ) ^ k - μ n| := abs_sub_le _ _ _
          _ ≤ D / 2 ^ (k + 1) + (D - D / 2 ^ k) := add_le_add (key k) ih
          _ = D - D / 2 ^ (k + 1) := by rw [pow_succ]; field_simp; ring
    refine ⟨key k, ?_⟩
    have : 0 ≤ D / (2 : ℝ) ^ k := by positivity
    linarith [tele k]
