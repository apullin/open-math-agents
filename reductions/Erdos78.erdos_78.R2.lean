import FormalConjectures.ErdosProblems.«78»

/-!
Reduction for Erdos Problem 78: from powers of two to all vertex counts.

The open core (H1) assumes weakly explicit Ramsey graphs only on the sparse
subsequence of vertex counts `2 ^ k`, with homogeneous sets bounded by
`c * k`. The two remaining hypotheses are pure complexity theory: polytime
maps compose (H2), and unary padding up to the next power of two is polytime
(H3). The transfer to every `n` embeds the `n`-vertex prefix into the
`2 ^ Nat.size n` graph; the constant degrades from `c` to `2 * c / log 2`,
which stays positive. This split differs from R1: no self-complementarity
and no P4 blowup are needed, since H1 already controls both cliques and
independent sets.
-/

namespace OMA.R_Erdos78_erdos_78_R2

open Filter Real ComplexityTheory Erdos78

/-- Open core: weakly explicit Ramsey graphs on powers of two, with the
logarithmic bound in terms of the exponent. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
    ∀ᶠ k : ℕ in atTop,
      NoHomogeneousSet (explicitGraph adj (2 ^ k)) ⌈c * (k : ℝ)⌉₊

/-- Composition of polynomial-time maps for the weakly explicit adjacency oracle types. -/
def H2 : Prop :=
  ∀ (f : List Bool × ℕ × ℕ → List Bool × ℕ × ℕ) (g : List Bool × ℕ × ℕ → Bool),
    IsPolyTime f → IsPolyTime g → IsPolyTime (g ∘ f)

/-- Unary padding to the next power of two is polynomial time. -/
def H3 : Prop :=
  IsPolyTime (fun x : List Bool × ℕ × ℕ =>
    (List.replicate (2 ^ Nat.size x.1.length) true, x.2))

/-- The graph on the first `n` vertices embeds into the graph on `N ≥ n` vertices. -/
theorem padEmb (adj : List Bool × ℕ × ℕ → Bool) (n N : ℕ) (h : n ≤ N) :
    Nonempty (SimpleGraph.Embedding
      (SimpleGraph.fromRel fun u v : Fin n => adj (List.replicate N true, (u : ℕ), (v : ℕ)))
      (explicitGraph adj N)) :=
  ⟨{ toEmbedding := Fin.castLEEmb h
     map_rel_iff' := by
       intro a b
       simp [explicitGraph, SimpleGraph.fromRel_adj, Fin.ext_iff] }⟩

/-- `NoHomogeneousSet` transfers from `explicitGraph adj N` down to its `n`-vertex prefix. -/
theorem noHom_transfer (adj : List Bool × ℕ × ℕ → Bool) (n N m : ℕ) (h : n ≤ N)
    (H : NoHomogeneousSet (explicitGraph adj N) m) :
    NoHomogeneousSet
      (SimpleGraph.fromRel fun u v : Fin n => adj (List.replicate N true, (u : ℕ), (v : ℕ))) m := by
  obtain ⟨h1, h2⟩ := H
  obtain ⟨e⟩ := padEmb adj n N h
  exact ⟨h1.comap ⟨e.toCopy⟩, h2.comap ⟨(SimpleGraph.Embedding.complEquiv e).toCopy⟩⟩

/-- Binary length bound: for `n ≥ 2`, `Nat.size n ≤ 2 * log n / log 2`. -/
theorem size_le_two_log (n : ℕ) (hn : 2 ≤ n) :
    (Nat.size n : ℝ) ≤ 2 * Real.log n / Real.log 2 := by
  have hs : 0 < Nat.size n := Nat.size_pos.2 (by omega)
  have hp : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.1 (by omega)
  have hpR : (2 : ℝ) ^ (Nat.size n - 1) ≤ (n : ℝ) := by exact_mod_cast hp
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : ((Nat.size n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpR
  have hn2 : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hcast : ((Nat.size n - 1 : ℕ) : ℝ) = (Nat.size n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at hlog
  rw [le_div_iff₀ hl2]
  nlinarith

theorem main : H1 → H2 → H3 → type_of% @Erdos78.erdos_78 := by
  rintro ⟨c, hc, adj, hadj, hev⟩ h2 h3
  set pad : List Bool × ℕ × ℕ → List Bool × ℕ × ℕ :=
    fun x => (List.replicate (2 ^ Nat.size x.1.length) true, x.2) with hpad
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * c / Real.log 2, by positivity, adj ∘ pad, h2 pad adj h3 hadj, ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine eventually_atTop.2 ⟨max 2 (2 ^ K), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hsK : K ≤ Nat.size n := by
    have : K < Nat.size n + 1 := by
      rw [Nat.lt_succ_iff]
      exact (Nat.lt_size.2 (le_trans (le_max_right _ _) hn)).le
    omega
  have hbig := hK _ hsK
  have hsub := noHom_transfer adj n (2 ^ Nat.size n) ⌈c * (Nat.size n : ℝ)⌉₊
    (Nat.lt_size_self n).le hbig
  have hgr : explicitGraph (adj ∘ pad) n =
      SimpleGraph.fromRel fun u v : Fin n =>
        adj (List.replicate (2 ^ Nat.size n) true, (u : ℕ), (v : ℕ)) := by
    simp [explicitGraph, hpad]
  have hm : ⌈c * (Nat.size n : ℝ)⌉₊ ≤ ⌈2 * c / Real.log 2 * Real.log n⌉₊ := by
    apply Nat.ceil_mono
    have hsz := size_le_two_log n hn2
    calc c * (Nat.size n : ℝ) ≤ c * (2 * Real.log n / Real.log 2) :=
          mul_le_mul_of_nonneg_left hsz hc.le
      _ = 2 * c / Real.log 2 * Real.log n := by ring
  rw [hgr]
  exact ⟨hsub.1.mono hm, hsub.2.mono hm⟩

end OMA.R_Erdos78_erdos_78_R2
