import OMAStatements.S_mo_446692

-- Problem: mo-446692
-- Credit: @apullin

open Polynomial
namespace FiberContraction

theorem contract (V : Type*) (C : V → Type*) (A : Type*) (G : SimpleGraph V)
    (hG : G.Connected) (f : (Σ i, C i) → A)
    (hc : ∀ i (x y : C i), f ⟨i, x⟩ = f ⟨i, y⟩)
    (he : ∀ i j, G.Adj i j → ∃ (x : C i) (y : C j), f ⟨i, x⟩ = f ⟨j, y⟩)
    (p q : Σ i, C i) : f p = f q := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  obtain ⟨w⟩ := hG i j
  induction w with
  | nil => exact hc _ x y
  | cons h _ ih =>
    obtain ⟨a, b, hab⟩ := he _ _ h
    exact (hc _ x a).trans (hab.trans (ih b y))

theorem chain (n : ℕ) : (OMA.S_mo_446692.pathGraph n).Connected := by
  apply (SimpleGraph.pathGraph_connected n).mono
  intro i j hij
  exact SimpleGraph.pathGraph_adj.mp hij

theorem reversedCoeff {k : Type*} [Field k] (g : k[X]) {d i : ℕ} (hi : i ≤ d) :
    (∑ j ∈ Finset.range (d + 1), C (g.coeff j) * X ^ (d - j)).coeff (d - i) =
      g.coeff i := by
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · simp [coeff_C_mul_X_pow]
  · intro j hj hji
    rw [Finset.mem_range] at hj
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

theorem ratio {k : Type*} [Field k] (p q : k[X]) (hq : IsUnit q)
    (hp : p.natDegree ≤ q.natDegree) : ∃ c : k, p = C c * q := by
  have h := natDegree_eq_zero_of_isUnit hq
  have eq := eq_C_of_natDegree_eq_zero h
  have hn : q.coeff 0 ≠ 0 := by
    intro hz
    exact hq.ne_zero (eq.trans (by rw [hz, map_zero]))
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  calc
    p = C (p.coeff 0) := eq_C_of_natDegree_le_zero (hp.trans h.le)
    _ = C (p.coeff 0 / q.coeff 0) * C (q.coeff 0) := by
      rw [← map_mul, div_mul_cancel₀ _ hn]
    _ = _ := by rw [← eq]

theorem glue {k : Type*} [Field k] (f g : k[X]) (d : ℕ)
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (h : ∀ i : ℕ, i ≤ 2 * d → (f * X ^ d).coeff i =
      (∑ j ∈ Finset.range (d + 1), C (g.coeff j) * X ^ (d - j)).coeff i) :
    ∃ c : k, f = C c ∧ g = C c := by
  -- The two supports can overlap only in degree d.
  refine ⟨f.coeff 0, ?_, ?_⟩
  · ext n
    rw [coeff_C]
    by_cases hn : n = 0
    · simp [hn]
    rw [if_neg hn]
    by_cases hd : n ≤ d
    · rw [← coeff_mul_X_pow f d n, h (n + d) (by omega), finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j _
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · ext n
    rw [coeff_C]
    by_cases hd : n ≤ d
    · rw [← reversedCoeff g hd, ← h (d - n) (by omega), coeff_mul_X_pow']
      by_cases hn : n = 0
      · simp [hn]
      · rw [if_neg (by omega), if_neg hn]
    · rw [if_neg (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)

end FiberContraction

open FiberContraction

theorem OMA.solution : type_of% @OMA.S_mo_446692.main := by
  refine ⟨contract, ?_, chain, ?_, ?_, ?_, ?_⟩
  · intro V B A G ht
    exact contract V B A G ht.isConnected
  · intro k _ f g h
    refine ⟨g.coeff 0, ?_⟩
    ext n
    rw [h, coeff_C]
  · intro k _
    exact glue
  · intro k _
    exact ratio
  · intro X A _ _ _ U hU f₁ f₂ h₁ h₂ he
    exact Continuous.ext_on hU h₁ h₂ (fun x hx => he x hx)
