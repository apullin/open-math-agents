import FormalConjectures.ErdosProblems.«120»
import Mathlib

/-!
Reduction Erdos120.erdos_120.R3 of Erdős Problem 120 (Erdős similarity problem).

This refines reductions R1 and R2 by isolating a normalized superlacunary core.
Every infinite set is good provided three classes of null sequences are good:
* H1: ratio → 1, the theorem of Falconer (1984), proved in R1.H1;
* H2: ratios eventually bounded below but not tending to 1, subsumed by R2.H1;
* H3: the remaining normalized core, ratio → 0 with a uniform one-half gap
  at every step (tails of superlacunary sequences are subsets, and a superset
  of a good set is good, so dropping head terms is free).
The proof reuses the R1/R2 transport lemmas and diagonal extraction.
No computer search was used.
-/

open Filter Topology MeasureTheory Erdos120

namespace OMA.R_Erdos120_erdos_120_R3

/-- Falconer 1984 case: slowly decaying null sequences are not universal. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1) → Erdos120For (Set.range a)

/-- Bounded-below non-convergent case, subsumed by R2.H1. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ a (n + 1) / a n) →
    ¬ Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1) → Erdos120For (Set.range a)

/-- Normalized superlacunary core: ratio → 0 with a uniform one-half gap. -/
def H3 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 0) →
    (∀ n, a (n + 1) ≤ 1 / 2 * a n) → Erdos120For (Set.range a)

lemma good_mono {A B : Set ℝ} (h : B ⊆ A) (hB : Erdos120For B) : Erdos120For A := by
  obtain ⟨E, hE, hv, hno⟩ := hB
  exact ⟨E, hE, hv, fun a b ha hsub => hno a b ha ((Set.image_mono h).trans hsub)⟩

lemma good_affine {A : Set ℝ} (c d : ℝ) (hc : c ≠ 0) (hA : Erdos120For A) :
    Erdos120For ((fun x => c * x + d) '' A) := by
  obtain ⟨E, hE, hv, hno⟩ := hA
  refine ⟨E, hE, hv, fun a b ha hsub => ?_⟩
  apply hno (a * c) (a * d + b) (mul_ne_zero ha hc)
  have himage : (fun x => (a * c) * x + (a * d + b)) '' A =
      (fun x => a * x + b) '' ((fun x => c * x + d) '' A) := by
    rw [Set.image_image]
    congr 1
    funext x
    ring
  rw [himage]
  exact hsub

lemma good_unbounded {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) : Erdos120For A := by
  refine ⟨Set.Icc 0 1, measurableSet_Icc, by simp [Real.volume_Icc], fun a b ha hsub => hA ?_⟩
  have hK : IsCompact ((fun y => (y - b) / a) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (by fun_prop)
  refine hK.isBounded.subset ?_
  intro x hx
  refine ⟨a * x + b, hsub ⟨x, hx, rfl⟩, ?_⟩
  field_simp
  ring

lemma exists_superlac_subseq {a : ℕ → ℝ} (ha : StrictAnti a) (hpos : ∀ n, 0 < a n)
    (hlim : Tendsto a atTop (𝓝 0))
    (hbelow : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ a (n + 1) / a n) :
    ∃ b : ℕ → ℝ, Set.range b ⊆ Set.range a ∧ StrictAnti b ∧ (∀ n, 0 < b n) ∧
      Tendsto b atTop (𝓝 0) ∧ Tendsto (fun k => b (k + 1) / b k) atTop (𝓝 0) := by
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, a (n + 1) / a n < ε := by
    intro ε hε N
    by_contra h
    push_neg at h
    exact hbelow ⟨ε, hε, eventually_atTop.2 ⟨N, h⟩⟩
  choose f hf using fun (k N : ℕ) => hsmall ((1 / 2 : ℝ) ^ k) (by positivity) N
  let n : ℕ → ℕ := fun k => Nat.rec (f 0 0) (fun j prev => f (j + 1) (prev + 1)) k
  have hn_succ (k : ℕ) : n (k + 1) = f (k + 1) (n k + 1) := rfl
  have hnstep (k : ℕ) : n k + 1 ≤ n (k + 1) := by
    rw [hn_succ]
    exact (hf (k + 1) (n k + 1)).1
  have hnmono : StrictMono n :=
    strictMono_nat_of_lt_succ fun k => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnstep k)
  have hnratio (k : ℕ) : a (n k + 1) / a (n k) < (1 / 2 : ℝ) ^ k := by
    cases k with
    | zero => exact (hf 0 0).2
    | succ k =>
      rw [hn_succ]
      exact (hf (k + 1) (n k + 1)).2
  let b : ℕ → ℝ := fun k => a (n k)
  have hbanti : StrictAnti b := fun i j hij => ha (hnmono hij)
  have hbpos : ∀ k, 0 < b k := fun k => hpos (n k)
  have hblim : Tendsto b atTop (𝓝 0) := hlim.comp hnmono.tendsto_atTop
  have hbratio (k : ℕ) : b (k + 1) / b k < (1 / 2 : ℝ) ^ k := by
    have hnum : b (k + 1) ≤ a (n k + 1) := ha.antitone (hnstep k)
    have hden : 0 < b k := hbpos k
    exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right hden).2 hnum) (hnratio k)
  have hbrlim : Tendsto (fun k => b (k + 1) / b k) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => div_nonneg (hbpos (k + 1)).le (hbpos k).le)
      (fun k => (hbratio k).le)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨b, ?_, hbanti, hbpos, hblim, hbrlim⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨n k, rfl⟩

lemma normalize_half_gap {b : ℕ → ℝ} (hbanti : StrictAnti b) (hbpos : ∀ n, 0 < b n)
    (hblim : Tendsto b atTop (𝓝 0))
    (hbrlim : Tendsto (fun k => b (k + 1) / b k) atTop (𝓝 0)) :
    ∃ c : ℕ → ℝ, Set.range c ⊆ Set.range b ∧ StrictAnti c ∧ (∀ n, 0 < c n) ∧
      Tendsto c atTop (𝓝 0) ∧ Tendsto (fun n => c (n + 1) / c n) atTop (𝓝 0) ∧
      (∀ n, c (n + 1) ≤ 1 / 2 * c n) := by
  have hev : ∀ᶠ k in atTop, b (k + 1) / b k < 1 / 2 :=
    hbrlim.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  set c : ℕ → ℝ := fun k => b (k + N) with hc
  have hshift : StrictMono (fun k => k + N) :=
    strictMono_nat_of_lt_succ fun k => by
      show k + N < k + 1 + N
      omega
  have hsub : Set.range c ⊆ Set.range b := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k + N, rfl⟩
  have hcanti : StrictAnti c := fun i j hij => hbanti (hshift hij)
  have hcpos : ∀ k, 0 < c k := fun k => hbpos (k + N)
  have hclim : Tendsto c atTop (𝓝 0) := hblim.comp hshift.tendsto_atTop
  have hcratio_eq : (fun n => c (n + 1) / c n) =
      (fun k => b (k + 1) / b k) ∘ (fun n => n + N) := by
    funext n
    simp only [Function.comp_apply, hc]
    congr 1
    congr 1
    omega
  have hcrlim : Tendsto (fun n => c (n + 1) / c n) atTop (𝓝 0) := by
    rw [hcratio_eq]
    exact hbrlim.comp hshift.tendsto_atTop
  have hcgap : ∀ n, c (n + 1) ≤ 1 / 2 * c n := by
    intro n
    have hm : n + N ≥ N := Nat.le_add_left N n
    have hlt := hN (n + N) hm
    have hposm : (0 : ℝ) < b (n + N) := hbpos (n + N)
    have hle : b (n + N + 1) < 1 / 2 * b (n + N) := (div_lt_iff₀ hposm).mp hlt
    have heq : n + 1 + N = n + N + 1 := by omega
    simp only [hc]
    rw [heq]
    exact hle.le
  exact ⟨c, hsub, hcanti, hcpos, hclim, hcrlim, hcgap⟩

lemma good_null (h1 : H1) (h2 : H2) (h3 : H3) (a : ℕ → ℝ) (ha : StrictAnti a)
    (hpos : ∀ n, 0 < a n) (hlim : Tendsto a atTop (𝓝 0)) : Erdos120For (Set.range a) := by
  by_cases hr1 : Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1)
  · exact h1 a ha hpos hlim hr1
  · by_cases hbelow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ a (n + 1) / a n
    · exact h2 a ha hpos hlim hbelow hr1
    · obtain ⟨b, hbsub, hbanti, hbpos, hblim, hbrlim⟩ :=
        exists_superlac_subseq ha hpos hlim hbelow
      obtain ⟨c, hcsub, hcanti, hcpos, hclim, hcrlim, hcgap⟩ :=
        normalize_half_gap hbanti hbpos hblim hbrlim
      exact good_mono (hcsub.trans hbsub) (h3 c hcanti hcpos hclim hcrlim hcgap)

theorem main : H1 → H2 → H3 → type_of% @Erdos120.erdos_120 := by
  intro h1 h2 h3 A hA
  by_cases hb : Bornology.IsBounded A
  swap
  · exact good_unbounded hb
  set f : ℕ → ℝ := fun n => (hA.natEmbedding A n : ℝ) with hf
  have finj : Function.Injective f := by
    intro m n hmn
    exact (hA.natEmbedding A).injective (Subtype.ext hmn)
  have fA : ∀ n, f n ∈ A := fun n => (hA.natEmbedding A n).2
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) f
  set v : ℕ → ℝ := fun n => f (g n) with hv
  have vA : Set.range v ⊆ A := by rintro _ ⟨n, rfl⟩; exact fA _
  have hbdA : BddAbove (Set.range v) := hb.bddAbove.mono vA
  have hbdB : BddBelow (Set.range v) := hb.bddBelow.mono vA
  rcases hg with hinc | hdec
  · have hvm : StrictMono v := fun m n hmn => hinc m n hmn
    set L := ⨆ i, v i with hL
    have hT : Tendsto v atTop (𝓝 L) := tendsto_atTop_ciSup hvm.monotone hbdA
    set w : ℕ → ℝ := fun n => L - v n with hw
    have wpos : ∀ n, 0 < w n := fun n => by
      have hle := le_ciSup hbdA (n + 1)
      have hlt := hvm (Nat.lt_succ_self n)
      simp only [hw]
      linarith
    have wanti : StrictAnti w := fun m n hmn => by
      have hlt := hvm hmn
      simp only [hw]
      linarith
    have wlim : Tendsto w atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := L)).sub hT
      simpa using h
    have hgood := good_affine (-1) L (by norm_num) (good_null h1 h2 h3 w wanti wpos wlim)
    have hset : (fun x => -1 * x + L) '' Set.range w = Set.range v := by
      rw [← Set.range_comp]
      congr 1
      funext n
      simp only [Function.comp, hw]
      ring
    rw [hset] at hgood
    exact good_mono vA hgood
  · have hva : StrictAnti v := by
      intro m n hmn
      have h := hdec m n hmn
      have hne : v n ≠ v m := by
        intro he
        exact (ne_of_lt hmn).symm (g.injective (finj he))
      exact lt_of_le_of_ne (not_lt.mp h) hne
    set L := ⨅ i, v i with hL
    have hT : Tendsto v atTop (𝓝 L) := tendsto_atTop_ciInf hva.antitone hbdB
    set w : ℕ → ℝ := fun n => v n - L with hw
    have wpos : ∀ n, 0 < w n := fun n => by
      have hle := ciInf_le hbdB (n + 1)
      have hlt := hva (Nat.lt_succ_self n)
      simp only [hw]
      linarith
    have wanti : StrictAnti w := fun m n hmn => by
      have hlt := hva hmn
      simp only [hw]
      linarith
    have wlim : Tendsto w atTop (𝓝 0) := by
      have h := hT.sub (tendsto_const_nhds (x := L))
      simpa using h
    have hgood := good_affine 1 L (by norm_num) (good_null h1 h2 h3 w wanti wpos wlim)
    have hset : (fun x => 1 * x + L) '' Set.range w = Set.range v := by
      rw [← Set.range_comp]
      congr 1
      funext n
      simp only [Function.comp, hw]
      ring
    rw [hset] at hgood
    exact good_mono vA hgood

end OMA.R_Erdos120_erdos_120_R3
