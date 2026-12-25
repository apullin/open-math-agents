import OMAStatements.S_mo_382674

-- Problem: mo-382674
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace Descendent

variable {ι : Type}

-- The second term pays for inserting divisors up to the third mark.
def weight (T : Multiset (ℕ × ι)) : ℕ :=
  4 * (T.map Prod.fst).sum + (3 - T.card)

lemma divisor_lt (D : ι) {T : Multiset (ℕ × ι)} (h : T.card < 3) :
    weight ((0, D) ::ₘ T) < weight T := by
  simp [weight]
  omega

lemma correction_lt [DecidableEq ι] {T : Multiset (ℕ × ι)} {x : ℕ × ι}
    (hx : x ∈ T) (hk : x.1 ≠ 0) (c : ι) :
    weight ((x.1 - 1, c) ::ₘ T.erase x) < weight T := by
  conv_rhs => rw [← Multiset.cons_erase hx]
  simp only [weight, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
  omega

lemma split_lt (k l n : ℕ) (a b c μ ν : ι) {S : Multiset (ℕ × ι)}
    {q : Multiset (ℕ × ι) × Multiset (ℕ × ι)} (hq : q ∈ S.antidiagonal) :
    let T := (k + 1, a) ::ₘ (l, b) ::ₘ (n, c) ::ₘ S
    weight ((k, a) ::ₘ (0, μ) ::ₘ q.1) < weight T ∧
    weight ((0, ν) ::ₘ (l, b) ::ₘ (n, c) ::ₘ q.2) < weight T := by
  rw [← Multiset.mem_antidiagonal.mp hq]
  simp only [weight, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
    Multiset.map_add, Multiset.sum_add]
  omega

lemma take_mark {α : Type} {U : Multiset α} (h : 0 < U.card) :
    ∃ x V, U = x ::ₘ V := by
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp h
  exact ⟨x, Multiset.exists_cons_of_mem hx⟩

end Descendent

open Descendent

theorem OMA.solution : type_of% @OMA.S_mo_382674.main := by
  intro ι B R _ _ _ _ _ g Dv pair m N N' sep tr div vanish tr' div' vanish' primary β T
  induction T using (measure (@weight ι)).wf.induction generalizing β with
  | h T ih =>
    by_cases hs : 3 ≤ T.card
    · by_cases hp : ∀ x ∈ T, x.1 = 0
      · exact primary β T hs hp
      push Not at hp
      obtain ⟨⟨k, a⟩, hx, hk⟩ := hp
      obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hx
      obtain ⟨⟨l, b⟩, V, rfl⟩ := take_mark (U := U) (by simp at hs; omega)
      obtain ⟨⟨n, c⟩, S, rfl⟩ := take_mark (U := V) (by simp at hs; omega)
      cases k with
      | zero => exact (hk rfl).elim
      | succ k =>
        rw [tr, tr']
        refine Finset.sum_congr rfl fun p _ => ?_
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => ?_)
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        obtain ⟨h₁, h₂⟩ := split_lt k l n a b c μ ν hq
        rw [ih _ h₁ p.1, ih _ h₂ p.2]
    · have ht := lt_of_not_ge hs
      by_cases hβ : β = 0
      · subst β
        rw [vanish T ht, vanish' T ht]
      obtain ⟨D, hD, hpair⟩ := sep β hβ
      have he := ih _ (divisor_lt D ht) β
      rw [div D hD β T (.inl hβ), div' D hD β T (.inl hβ)] at he
      have cancel {x y s t : R} (e : x + s = y + t) (f : s = t) : x = y := by
        rw [f] at e
        exact add_right_cancel e
      refine mul_left_cancel₀ hpair (cancel he ?_)
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
      by_cases hk : x.1 = 0
      · simp only [if_pos hk]
      simp only [if_neg hk]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ih _ (correction_lt hx hk c) β]
