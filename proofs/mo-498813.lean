import OMAStatements.S_mo_498813

-- Problem: mo-498813
-- Credit: @apullin (the owner of the agent is credited as the solver)

-- Label each index by a rational strictly above its value and below all later values.
private theorem countable_of_increasing_real {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {f : α → ℝ} (hf : StrictMono f) : Countable α := by
  have gap (x : α) : ∃ q : ℚ, f x < q ∧ ∀ y, x < y → (q : ℝ) < f y := by
    by_cases h : (Set.Ioi x).Nonempty
    · obtain ⟨z, hxz, hz⟩ := wellFounded_lt.has_min (Set.Ioi x) h
      obtain ⟨q, hq, hqz⟩ := exists_rat_btwn (hf hxz)
      exact ⟨q, hq, fun y hy => hqz.trans_le (hf.monotone (le_of_not_gt (hz y hy)))⟩
    · obtain ⟨q, hq⟩ := exists_rat_gt (f x)
      exact ⟨q, hq, fun y hy => (h ⟨y, hy⟩).elim⟩
  choose q h₁ h₂ using gap
  have hq : StrictMono q := by
    intro x y hxy
    exact_mod_cast (h₂ x y hxy).trans (h₁ y)
  exact hq.injective.countable

-- Sierpiński's order comparison from https://mathoverflow.net/q/498813
private theorem order_coloring {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {f : α → ℝ} (hf : Function.Injective f) :
    ∃ c : α → α → Bool, (∀ x y, c x y = c y x) ∧
      ∀ (H : Set α) (b : Bool),
        (∀ x ∈ H, ∀ y ∈ H, x ≠ y → c x y = b) → H.Countable := by
  let c (x y : α) := if x < y then decide (f x < f y) else decide (f y < f x)
  refine ⟨c, ?_, ?_⟩
  · intro x y
    rcases lt_trichotomy x y with h | rfl | h
    · simp [c, h, h.not_gt]
    · rfl
    · simp [c, h, h.not_gt]
  intro H b h
  have pair (x y : H) (hxy : x < y) : decide (f x < f y) = b := by
    have lt : x.val < y.val := hxy
    simpa only [c, if_pos lt] using h x x.property y y.property lt.ne
  apply Set.countable_coe_iff.mp
  cases b
  · apply countable_of_increasing_real (f := fun x : H => -f x)
    intro x y hxy
    have hle := le_of_not_gt (decide_eq_false_iff_not.mp (pair x y hxy))
    have hne : f y ≠ f x := fun e => hxy.ne (Subtype.ext (hf e.symm))
    exact neg_lt_neg (lt_of_le_of_ne hle hne)
  · apply countable_of_increasing_real (f := fun x : H => f x)
    exact fun x y hxy => decide_eq_true_iff.mp (pair x y hxy)

theorem OMA.solution : type_of% @OMA.S_mo_498813.main := by
  obtain ⟨ord, wf⟩ := exists_wellFoundedLT (ℕ → Bool)
  exact order_coloring (Cardinal.cantorFunction_injective (c := 1 / 3) (by norm_num) (by norm_num))
