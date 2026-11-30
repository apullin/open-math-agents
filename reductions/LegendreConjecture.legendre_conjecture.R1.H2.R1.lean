import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1
import Mathlib

/-! Reduction of the open Legendre tail to Andrica above a threshold plus a finite check.

H1 is Andrica's inequality for consecutive primes above 1000 squared.
H2 is the finite range just above 1000, closable by verified computation.
The passage from Andrica to Legendre is elementary: if p is the largest
prime up to m squared and q the next prime, then sqrt q < 1 + sqrt p, so q
lands strictly between m squared and (m + 1) squared. Bertrand's postulate
at 1000 squared bridges the gap between the finite range and the threshold. -/

namespace OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) → 1000 ^ 2 < p →
    Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1415 →
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

theorem main :
    H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_R1.H2 := by
  intro hA hfin n hn
  by_cases hle : n ≤ 1415
  · exact hfin n hn hle
  · have hgt : 1415 < n := not_le.mp hle
    have hn1416 : 1416 ≤ n := hgt
    have hsq1416 : (1416 : ℕ) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn1416 2
    norm_num at hsq1416
    obtain ⟨r, hrP, hrlo, hrhi⟩ := Nat.bertrand (1000 ^ 2) (by norm_num)
    norm_num at hrlo hrhi
    have hrle : r ≤ n ^ 2 := by omega
    classical
    let S : Finset ℕ := Finset.filter Nat.Prime (Finset.range (n ^ 2 + 1))
    have hmem_r : r ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hrP⟩
    have hne : S.Nonempty := ⟨r, hmem_r⟩
    set p : ℕ := S.max' hne with hpdef
    have hp_mem : p ∈ S := Finset.max'_mem S hne
    have hpP : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hp_le : p ≤ n ^ 2 := by
      have h := (Finset.mem_filter.mp hp_mem).1
      have h2 := Finset.mem_range.mp h
      omega
    have hr_lep : r ≤ p := Finset.le_max' S r hmem_r
    have hTp : 1000 ^ 2 < p := by
      have e : (1000 : ℕ) ^ 2 = 1000000 := by norm_num
      omega
    obtain ⟨qq, hqqle, hqqP⟩ := Nat.exists_infinite_primes (p + 1)
    have hex : ∃ q, p < q ∧ q.Prime := ⟨qq, by omega, hqqP⟩
    set q : ℕ := Nat.find hex with hqdef
    obtain ⟨hpq, hqP⟩ := Nat.find_spec hex
    have hq_min : ∀ m, p < m ∧ m.Prime → q ≤ m :=
      fun m hm => Nat.find_min' hex hm
    have hconsec : ∀ rr, p < rr → rr < q → ¬ rr.Prime := by
      intro rr hpr hrq hrP
      have h := hq_min rr ⟨hpr, hrP⟩
      omega
    have hlo : n ^ 2 < q := by
      by_contra h
      have hle2 : q ≤ n ^ 2 := not_lt.mp h
      have hmem : q ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hqP⟩
      have hle3 := Finset.le_max' S q hmem
      omega
    have hAnd : Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1 :=
      hA p q hpP hqP hpq hconsec hTp
    have hp_cast : (p : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hp_le
    have hpsqrt : Real.sqrt (p : ℝ) ≤ (n : ℝ) := by
      have h := Real.sqrt_le_sqrt hp_cast
      rwa [Real.sqrt_sq (Nat.cast_nonneg n)] at h
    have hq : Real.sqrt (q : ℝ) < (n : ℝ) + 1 := by linarith
    have h3 : (q : ℝ) < ((n : ℝ) + 1) ^ 2 := by
      have hneg : -(((n : ℝ) + 1)) < Real.sqrt (q : ℝ) := by
        have hnn := Real.sqrt_nonneg (q : ℝ)
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have h := sq_lt_sq' hneg hq
      rwa [Real.sq_sqrt (Nat.cast_nonneg q)] at h
    have hcast2 : ((((n + 1) ^ 2 : ℕ)) : ℝ) = ((n : ℝ) + 1) ^ 2 := by
      push_cast; ring
    have hfin2 : q < (n + 1) ^ 2 := by
      have h4 : (q : ℝ) < ((((n + 1) ^ 2 : ℕ)) : ℝ) := by
        rw [hcast2]; exact h3
      exact_mod_cast h4
    exact ⟨q, Set.mem_Ioo.mpr ⟨hlo, hfin2⟩, hqP⟩

end OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1
