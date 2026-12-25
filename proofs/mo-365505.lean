import OMAStatements.S_mo_365505

-- Problem: mo-365505
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_365505

private theorem balanced_value {n : ℕ} [NeZero n] {X Y : Type*}
    [AddAction (AddCircle (1 : ℝ)) Y] (φ : (Fin n → X) → Y)
    (hφ : ∀ (k : ZMod n) (f : Fin n → X), φ (cyclicShift k f) = cyclicEmbed n k +ᵥ φ f)
    (a b : AddCircle (1 : ℝ) × (Fin n → X)) (h : indRel n X a b) :
    a.1 +ᵥ φ a.2 = b.1 +ᵥ φ b.2 := by
  obtain ⟨k, hθ, hf⟩ := h
  rw [hθ, hf, add_vadd, hφ]

private theorem translate_incl {n : ℕ} [NeZero n] {X : Type*}
    (θ : AddCircle (1 : ℝ)) (f : Fin n → X) :
    IndS1.vadd θ (IndS1.incl f) = Quotient.mk (indSetoid n X) (θ, f) := by
  change Quotient.mk (indSetoid n X) (θ + 0, f) = _
  rw [add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_365505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _ X x
    refine Quotient.inductionOn x ?_
    rintro ⟨θ, f⟩
    change Quotient.mk (indSetoid n X) (0 + θ, f) = _
    rw [zero_add]
  · intro n _ X φ ψ x
    refine Quotient.inductionOn x ?_
    rintro ⟨θ, f⟩
    change Quotient.mk (indSetoid n X) (φ + ψ + θ, f) =
      Quotient.mk (indSetoid n X) (φ + (ψ + θ), f)
    rw [add_assoc]
  · intro n _ X k f
    rw [translate_incl]
    symm
    apply Quotient.sound
    exact ⟨k, (zero_add _).symm, rfl⟩
  · intro n _ X Y _ φ hφ
    let Φ : IndS1 n X → Y := Quotient.lift
      (fun a => a.1 +ᵥ φ a.2) (balanced_value φ hφ)
    refine ⟨Φ, ⟨?_, ?_⟩, ?_⟩
    · intro θ x
      refine Quotient.inductionOn x ?_
      rintro ⟨ψ, f⟩
      exact add_vadd θ ψ (φ f)
    · intro f
      exact zero_vadd _ (φ f)
    · rintro Ψ ⟨hact, hincl⟩
      funext x
      refine Quotient.inductionOn x ?_
      rintro ⟨θ, f⟩
      rw [← translate_incl, hact, hincl, translate_incl]
      rfl
