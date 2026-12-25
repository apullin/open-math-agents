import OMAStatements.S_mo_96739

-- Problem: mo-96739
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_96739 MvPolynomial

private theorem finite_stage {α B : Type} [CommRing B] [Algebra ℝ B]
    {G : ℕ → Subalgebra ℝ B} (mono : Monotone G) (exh : ∀ y, ∃ l, y ∈ G l)
    (s : Finset α) (f : α → B) : ∃ l, ∀ x ∈ s, f x ∈ G l := by
  choose n hn using exh
  refine ⟨s.sup (fun x => n (f x)), fun x hx => ?_⟩
  exact mono (Finset.le_sup (f := fun x => n (f x)) hx) (hn (f x))

private theorem deriv_adjoin {A : Type} [CommRing A] [Algebra ℝ A]
    {s : Set A} {T : Subalgebra ℝ A} (D : Derivation ℝ A A)
    (inc : Algebra.adjoin ℝ s ≤ T) (hd : ∀ x ∈ s, D x ∈ T)
    {z : A} (hz : z ∈ Algebra.adjoin ℝ s) : D z ∈ T := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hd x hx
  | algebraMap r => rw [D.map_algebraMap]; exact T.zero_mem
  | add x y _ _ dx dy => rw [map_add]; exact T.add_mem dx dy
  | mul x y hx hy dx dy =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact T.add_mem (T.mul_mem (inc hx) dy) (T.mul_mem (inc hy) dx)

theorem OMA.solution : type_of% @OMA.S_mo_96739.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B _ _ _ _ F G mono exh k hfg f
    obtain ⟨s, hs⟩ := hfg
    obtain ⟨l, hl⟩ := finite_stage mono exh s f
    refine ⟨l, ?_⟩
    rw [← hs, AlgHom.map_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨x, hx, rfl⟩
    exact hl x hx
  · intro A _ _ F mono exh k hfg D
    obtain ⟨s, hs⟩ := hfg
    obtain ⟨l, hl⟩ := finite_stage mono exh s D
    -- Both factors and their derivatives must lie in the chosen stage.
    refine ⟨max k l, ?_⟩
    have inc : Algebra.adjoin ℝ (s : Set A) ≤ F (max k l) := by
      rw [hs]
      exact mono (le_max_left k l)
    rw [← hs]
    exact fun _ hx => deriv_adjoin D inc (fun x h => mono (le_max_right k l) (hl x h)) hx
  · exact fun _ _ h => supported_mono (Set.Iio_subset_Iio h)
  · intro p
    refine ⟨p.vars.sup id + 1, mem_supported.mpr ?_⟩
    intro i hi
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  · intro k
    exact Subalgebra.fg_def.mpr ⟨_, (Set.finite_Iio k).image (X (R := ℝ)), rfl⟩
  · intro s
    refine ⟨rename s, fun k l => ?_⟩
    rw [rename_X, level, X_mem_supported]
    rfl
  · intro u
    refine ⟨mkDerivation ℝ u, mkDerivation_X ℝ u, ?_⟩
    intro D hD
    exact derivation_ext fun k => (hD k).trans (mkDerivation_X ℝ u k).symm
