import OMAStatements.S_arxiv_2609_29946

-- Problem: arxiv-2609.29946
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2609_29946
open Finset

variable {n m k : ℕ}

private theorem omitted (K : SingularGaussDiagram m (n + 1))
    (S : Finset (Fin m)) (h : S.card = n) : ∃ j, K.sing j ∉ S := by
  have lt : S.card < (univ.map K.sing).card := by simp [h]
  obtain ⟨a, ha, hmiss⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨j, _, rfl⟩ := mem_map.mp ha
  exact ⟨j, hmiss⟩

private theorem matches_congr (G : SignedGaussDiagram n) (K : SingularGaussDiagram m k)
    (S : Finset (Fin m)) (ε δ : Fin k → Bool)
    (h : ∀ i, K.sing i ∈ S → ε i = δ i) :
    MatchesAt G (resolve K ε) S ↔ MatchesAt G (resolve K δ) S := by
  classical
  have agree (a : Fin m) (ha : a ∈ S) :
      (resolve K ε).sign a = (resolve K δ).sign a ∧
      (resolve K ε).foot a = (resolve K δ).foot a ∧
      (resolve K ε).head a = (resolve K δ).head a := by
    by_cases e : ∃ i, K.sing i = a
    · have he := h e.choose (by rwa [e.choose_spec])
      simp [resolve, e, he]
    · simp [resolve, e]
  unfold MatchesAt
  apply exists_congr
  intro f
  by_cases hf : univ.map f = S
  · have hm (i : Fin n) : f i ∈ S := by
      rw [← hf]
      exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
    have hs (i : Fin n) := (agree (f i) (hm i)).1
    have he (x : Fin n ⊕ Fin n) :
        (resolve K ε).endpoint (Sum.map f f x) =
        (resolve K δ).endpoint (Sum.map f f x) := by
      cases x with
      | inl i => exact (agree (f i) (hm i)).2.1
      | inr i => exact (agree (f i) (hm i)).2.2
    simp only [hs, he]
  · simp [hf]

-- A weight independent of one coordinate cancels against the alternating sign.
private theorem cancel_coord (j : Fin k) (w : (Fin k → Bool) → ℤ)
    (hw : ∀ ε δ, (∀ i, i ≠ j → ε i = δ i) → w ε = w δ) :
    ∑ ε : Fin k → Bool, (∏ i, signInt (ε i)) * w ε = 0 := by
  let t (ε : Fin k → Bool) (i : Fin k) := if i = j then !ε i else ε i
  have off (ε : Fin k → Bool) (i : Fin k) (hi : i ≠ j) : t ε i = ε i := if_neg hi
  refine sum_ninvolution t ?_ ?_ (fun _ => mem_univ _) ?_
  · intro ε
    have rest : (∏ i ∈ univ.erase j, signInt (t ε i)) =
        ∏ i ∈ univ.erase j, signInt (ε i) := by
      refine prod_congr rfl fun i hi => ?_
      rw [off ε i (mem_erase.mp hi).1]
    have neg : signInt (t ε j) = -signInt (ε j) := by
      cases h : ε j <;> simp [t, h, signInt]
    rw [hw (t ε) ε (off ε),
      ← mul_prod_erase univ (fun i => signInt (ε i)) (mem_univ j),
      ← mul_prod_erase univ (fun i => signInt (t ε i)) (mem_univ j), rest, neg]
    simp
  · intro ε _ he
    have hh := congrFun he j
    cases h : ε j <;> simp [t, h] at hh
  · intro ε
    funext i
    by_cases hi : i = j <;> simp [t, hi]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_29946.main := by
  classical
  intro n m G K
  unfold singularPairing pairing
  simp only [Finset.mul_sum]
  -- Fix the support before choosing which singular crossing to toggle.
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S hS => ?_
  obtain ⟨j, hj⟩ := omitted K S (mem_powersetCard.mp hS).2
  apply cancel_coord j
  intro ε δ h
  have hmatch := matches_congr G K S ε δ fun i hi =>
    h i (by rintro rfl; exact hj hi)
  simp only [hmatch]
