import OMAStatements.S_mo_356653

-- Problem: mo-356653
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem coneEquivalence {L X : Type} (π : L → X) :
    Equivalence (fun p q : L × {t : ℝ // 0 ≤ t} =>
      p = q ∨ (p.2.1 = 0 ∧ q.2.1 = 0 ∧ π p.1 = π q.1)) := by
  refine ⟨fun _ => .inl rfl, ?_, ?_⟩
  · rintro p q (rfl | ⟨hp, hq, h⟩)
    · exact .inl rfl
    · exact .inr ⟨hq, hp, h.symm⟩
  · rintro p q r (rfl | ⟨hp, hq, h⟩) hqr
    · exact hqr
    rcases hqr with rfl | ⟨_, hr, h'⟩
    · exact .inr ⟨hp, hq, h⟩
    · exact .inr ⟨hp, hr, h.trans h'⟩

theorem OMA.solution : type_of% @OMA.S_mo_356653.main := by
  intro L X π R rel
  refine ⟨coneEquivalence π, ?_⟩
  intro C πc ρc mk
  have level (r : ℝ) (hr : r ≠ 0) (t : R) (ht : t.1 = r) :
      Function.Bijective (fun a : L => (⟨mk a t, ht⟩ : {q : C // (ρc q).1 = r})) := by
    constructor
    · intro a b h
      have hab : rel (a, t) (b, t) := Quotient.exact (congrArg Subtype.val h)
      rcases hab with he | hz
      · exact congrArg Prod.fst he
      · exact (hr (ht.symm.trans hz.1)).elim
    · rintro ⟨q, hq⟩
      obtain ⟨⟨a, u⟩, rfl⟩ := Quotient.exists_rep q
      exact ⟨a, Subtype.ext (congrArg (mk a) (Subtype.ext (ht.trans hq.symm)))⟩
  refine ⟨level 1 one_ne_zero ⟨1, zero_le_one⟩ rfl, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨q, hq⟩ ⟨p, hp⟩ h
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      obtain ⟨b, rfl⟩ := Quotient.exists_rep p
      apply Subtype.ext
      exact Quotient.sound (Or.inr ⟨hq, hp, congrArg Subtype.val h⟩)
    · rintro ⟨_, a, rfl⟩
      exact ⟨⟨mk a ⟨0, le_rfl⟩, rfl⟩, rfl⟩
  · intro lam hlam
    let f : L × R → L × R := fun p => (p.1, ⟨lam * p.2.1, mul_nonneg hlam p.2.2⟩)
    have hf : ∀ p q, rel p q → rel (f p) (f q) := by
      rintro p q (rfl | ⟨hp, hq, he⟩)
      · exact .inl rfl
      · exact .inr ⟨by simp [f, hp], by simp [f, hq], he⟩
    refine ⟨Quotient.map f hf, fun _ _ => rfl, ?_, ?_, ?_⟩
    · exact fun q => Quotient.inductionOn q (fun _ => rfl)
    · exact fun q => Quotient.inductionOn q (fun _ => rfl)
    · intro q
      obtain ⟨⟨a, t⟩, rfl⟩ := Quotient.exists_rep q
      intro ht
      change t.1 = 0 at ht
      exact congrArg (mk a) (Subtype.ext (show lam * t.1 = t.1 by simp [ht]))
  · intro φ
    refine ⟨fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      obtain ⟨⟨a, t⟩, rfl⟩ := Quotient.exists_rep q
      exact congrArg (mk a) (Subtype.ext (show Real.exp 0 * t.1 = t.1 by simp))
    · intro s u q
      obtain ⟨⟨a, t⟩, rfl⟩ := Quotient.exists_rep q
      exact congrArg (mk a) (Subtype.ext (show
        Real.exp (s + u) * t.1 = Real.exp s * (Real.exp u * t.1) by
          rw [Real.exp_add, mul_assoc]))
    · exact fun _ q => Quotient.inductionOn q (fun _ => rfl)
    · intro s q
      obtain ⟨⟨a, t⟩, rfl⟩ := Quotient.exists_rep q
      intro ht
      change t.1 = 0 at ht
      exact congrArg (mk a) (Subtype.ext (show Real.exp s * t.1 = t.1 by simp [ht]))
    · intro s
      exact level (Real.exp s) (Real.exp_pos s).ne'
        ⟨Real.exp s * 1, mul_nonneg (Real.exp_pos s).le zero_le_one⟩ (mul_one _)
