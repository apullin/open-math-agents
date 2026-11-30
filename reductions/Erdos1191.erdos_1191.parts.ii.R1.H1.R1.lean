import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R1

/-!
# Banded collision paths for dyadic Sidon blocks

Group earlier blocks by the dyadic size of their distance in block index.
A repeated positive difference gives an edge from the smaller to the larger
mark of the upper block, in the corresponding group. The hypothesis controls
the product of the path-length caps of these graphs. The longest path ending
at a mark gives one rank per group. Selecting a common rank vector removes
every repeat, even when the number of repeated differences is large.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1

open Finset
open scoped BigOperators

/-- Completed blocks supply the density. Cross-block differences may repeat,
provided that the one-group collision graphs have small path ranks in aggregate. -/
def H1 : Prop :=
  ∃ d e J : ℕ, ∀ M : ℕ, ∃ B : ℕ → Finset ℕ,
    (∀ j, B j ⊆ Ico (2^j) (2^(j+1))) ∧
    (∀ j, IsSidon (B j : Set ℕ)) ∧
    (∀ k, J ≤ k → k ≤ M → ∃ j < k, 2^k ≤ (B j).card^2 * (k+1)^d) ∧
    ∀ j ≤ M, ∃ L : Fin (Nat.log 2 j + 1) → ℕ,
      (∏ c, L c) ≤ (j+1)^e ∧
      ∀ c (w : ℕ → ℕ), (∀ n ≤ L c, w n ∈ B j) →
        (∀ n < L c, w n < w (n+1) ∧
          ∃ i < j, Nat.log 2 (j-i) = c.val ∧
            ∃ a ∈ B i, ∃ b ∈ B i, b < a ∧ a-b = w (n+1)-w n) → False

/-- Simultaneous thinning for finitely many relations with bounded path lengths. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (q : ℕ) (L : Fin q → ℕ) (R : Fin q → ℕ → ℕ → Prop),
    (∀ c (w : ℕ → ℕ), (∀ n ≤ L c, w n ∈ S) →
      (∀ n < L c, R c (w n) (w (n+1))) → False) →
    ∃ T ⊆ S, S.card ≤ T.card * (∏ c, L c) ∧
      ∀ c, ∀ a ∈ T, ∀ b ∈ T, ¬ R c a b

/-- A finite coloring has a fiber of at least the average size. -/
theorem large_subtype_fiber {α β : Type*} [Fintype β]
    (S : Finset α) (color : S → β) :
    ∃ T : Finset α, T ⊆ S ∧ S.card ≤ T.card * Fintype.card β ∧
      ∀ (x y : S), x.val ∈ T → y.val ∈ T → color x = color y := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha⟩ := hS
    let fiber (c : β) := S.attach.filter (fun x => color x = c)
    obtain ⟨c, -, hmax⟩ := exists_max_image (univ : Finset β) (fun c => (fiber c).card)
      ⟨color ⟨a, ha⟩, mem_univ _⟩
    refine ⟨(fiber c).map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, -, rfl⟩ := mem_map.mp hx
      exact y.property
    · rw [card_map, ← card_attach (s := S)]
      calc
        S.attach.card = ∑ b : β, (fiber b).card :=
          card_eq_sum_card_fiberwise (f := color) (fun _ _ => mem_univ _)
        _ ≤ ∑ _b : β, (fiber c).card := sum_le_sum hmax
        _ = _ := by simp [Nat.mul_comm]
    · intro x y hx hy
      obtain ⟨x', hx', heq⟩ := mem_map.mp hx
      obtain ⟨y', hy', heq'⟩ := mem_map.mp hy
      have hx'' : x' = x := Subtype.ext heq
      have hy'' : y' = y := Subtype.ext heq'
      exact (hx'' ▸ (mem_filter.mp hx').2).trans (hy'' ▸ (mem_filter.mp hy').2).symm
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    refine ⟨∅, empty_subset _, by simp [he], ?_⟩
    simp

/-- If paths in relation c have fewer than L c edges, simultaneous thinning loses at
most the product of the caps. The relations need not share an order. -/
theorem thin_by_path_caps {α ι : Type*} [Fintype ι] (S : Finset α) (L : ι → ℕ)
    (R : ι → α → α → Prop)
    (hR : ∀ c (w : ℕ → α), (∀ n ≤ L c, w n ∈ S) →
      (∀ n < L c, R c (w n) (w (n+1))) → False) :
    ∃ T ⊆ S, S.card ≤ T.card * (∏ c, L c) ∧
      ∀ c, ∀ a ∈ T, ∀ b ∈ T, ¬ R c a b := by
  classical
  let adm (c : ι) (a : S) (m : ℕ) :=
    ∃ w : ℕ → α, w m = a.val ∧ (∀ n ≤ m, w n ∈ S) ∧
      ∀ n < m, R c (w n) (w (n+1))
  have cap {c : ι} {a : S} {m : ℕ} (hm : adm c a m) : m < L c := by
    obtain ⟨w, -, hmem, hstep⟩ := hm
    by_contra! hc
    exact hR c w (fun n hn => hmem n (hn.trans hc))
      (fun n hn => hstep n (hn.trans_le hc))
  have zero_adm (c : ι) (a : S) : adm c a 0 :=
    ⟨fun _ => a.val, rfl, fun _ _ => a.property, by omega⟩
  have choose_rank (c : ι) (a : S) : ∃ m, adm c a m ∧ ∀ n, adm c a n → n ≤ m := by
    let A := (range (L c)).filter (adm c a)
    have hA : A.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (cap (zero_adm c a)),
      zero_adm c a⟩⟩
    obtain ⟨m, hm, hmax⟩ := exists_max_image A id hA
    refine ⟨m, (mem_filter.mp hm).2, fun n hn => ?_⟩
    exact hmax n (mem_filter.mpr ⟨mem_range.mpr (cap hn), hn⟩)
  choose rank h_rank h_max using choose_rank
  have rise (c : ι) (a b : S) (hab : R c a.val b.val) :
      rank c a < rank c b := by
    obtain ⟨w, hlast, hmem, hstep⟩ := h_rank c a
    let w' (n : ℕ) := if n ≤ rank c a then w n else b.val
    have hadm : adm c b (rank c a + 1) := by
      refine ⟨w', by simp [w'], ?_, ?_⟩
      · intro n _
        by_cases hn : n ≤ rank c a
        · simpa [w', hn] using hmem n hn
        · simp [w', hn]
      · intro n hn
        by_cases hn' : n < rank c a
        · simpa [w', if_pos hn'.le, if_pos (Nat.succ_le_of_lt hn')] using hstep n hn'
        · have heq : n = rank c a := by omega
          subst n
          simpa [w', hlast] using hab
    exact h_max c b _ hadm
  let color (a : S) (c : ι) : Fin (L c) := ⟨rank c a, cap (h_rank c a)⟩
  obtain ⟨T, hTS, hcard, hfiber⟩ := large_subtype_fiber S color
  refine ⟨T, hTS, by simpa [Fintype.card_pi] using hcard, ?_⟩
  intro c a ha b hb h
  let a' : S := ⟨a, hTS ha⟩
  let b' : S := ⟨b, hTS hb⟩
  have hval : rank c a' = rank c b' := congrArg Fin.val
    (congrFun (hfiber a' b' ha hb) c)
  exact (rise c a' b' h).ne hval

/-- Completed dyadic blocks with disjoint positive differences give the all-cutoff
bound if at each scale some earlier block supplies enough marks. -/
theorem prefixes_of_dyadic_packings (d J : ℕ)
    (hfam : ∀ M : ℕ, ∃ B : ℕ → Finset ℕ,
      (∀ j, B j ⊆ Ico (2^j) (2^(j+1))) ∧
      (∀ j, IsSidon (B j : Set ℕ)) ∧
      (∀ k, J ≤ k → k ≤ M → ∃ j < k, 2^k ≤ (B j).card^2 * (k+1)^d) ∧
      ∀ i j, i < j → ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ B j, ∀ v ∈ B j,
        b < a → v < u → a - b ≠ u - v) :
    OMA.R_Erdos1191_erdos_1191_parts_ii_R1.H1 := by
  classical
  refine ⟨d+1, 2^(max J 1), fun N => ?_⟩
  let M := Nat.log 2 N
  obtain ⟨B, hloc, hsid, hdense, hcross⟩ := hfam M
  let S := ((range (M+1)).biUnion B).filter (· ≤ N)
  have loc {j a} (ha : a ∈ B j) : 2^j ≤ a ∧ a < 2^(j+1) := mem_Ico.mp (hloc j ha)
  have label {j a} (ha : a ∈ B j) : Nat.log 2 a = j :=
    Nat.log_eq_of_pow_le_of_lt_pow (loc ha).1 (loc ha).2
  have own {a} (ha : a ∈ S) : a ∈ B (Nat.log 2 a) := by
    obtain ⟨j, -, hj⟩ := mem_biUnion.mp (mem_filter.mp ha).1
    rwa [label hj]
  refine ⟨S, mem_powerset.mpr ?_, ?_, ?_⟩
  · intro a ha
    have hpos : 0 < (2:ℕ)^(Nat.log 2 a) := by positivity
    have hlo := (loc (own ha)).1
    exact mem_Icc.mpr ⟨by omega, (mem_filter.mp ha).2⟩
  · intro k hk
    obtain ⟨hK, hkN⟩ := mem_Icc.mp hk
    let l := Nat.log 2 k
    have hJl : max J 1 ≤ l := Nat.le_log_of_pow_le (by decide) hK
    have hkM : l ≤ M := Nat.log_mono_right hkN
    obtain ⟨j, hjl, hd⟩ := hdense l ((le_max_left _ _).trans hJl) hkM
    have hk0 : k ≠ 0 := by
      have h : 0 < (2 : ℕ) ^ (max J 1) := by positivity
      omega
    have hlk : 2^l ≤ k := Nat.pow_log_le_self _ hk0
    have hcard : (B j).card ≤ (S.filter (· ≤ k)).card := by
      apply card_le_card
      intro a ha
      have hal : (2:ℕ)^(j+1) ≤ 2^l := Nat.pow_le_pow_right (by decide) hjl
      have hak : a ≤ k := ((loc ha).2.le.trans hal).trans hlk
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), ha⟩, hak.trans hkN⟩, hak⟩
    have hhi : k < 2^l * 2 := by
      have hk' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
      change k < 2^(l+1) at hk'
      rwa [Nat.pow_succ] at hk'
    have hbase : 2 ≤ l+1 := by have := (le_max_right J 1).trans hJl; omega
    calc
      k ≤ 2^l * 2 := hhi.le
      _ ≤ ((B j).card^2 * (l+1)^d) * (l+1) := Nat.mul_le_mul hd hbase
      _ ≤ ((S.filter (· ≤ k)).card^2 * (l+1)^d) * (l+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard 2))
      _ = _ := by rw [Nat.mul_assoc, ← pow_succ, Nat.add_comm l 1]
  · intro a ha b hb u hu v hv hba hvu hab huv heq
    have ha' := own ha
    have hb' : b ∈ B (Nat.log 2 a) := hab ▸ own hb
    have hu' := own hu
    have hv' : v ∈ B (Nat.log 2 u) := huv ▸ own hv
    rcases lt_trichotomy (Nat.log 2 a) (Nat.log 2 u) with hlt | hsame | hgt
    · exact (hcross _ _ hlt a ha' b hb' u hu' v hv' hba hvu heq).elim
    · exact (hsid (Nat.log 2 a)).eq_of_tsub ha' hb' (hsame.symm ▸ hu')
        (hsame.symm ▸ hv') hba hvu heq
    · exact (hcross _ _ hgt u hu' v hv' a ha' b hb' hvu hba heq.symm).elim

/-- The finite thinning step follows from the rank construction. -/
theorem path_caps_thinning : H2 := fun S _ L R => thin_by_path_caps S L R

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_ii_R1.H1 := by
  intro h hthin
  obtain ⟨d, e, J, hB⟩ := h
  apply prefixes_of_dyadic_packings (d+2*e) J
  intro M
  obtain ⟨B, hloc, hsid, hdense, hpaths⟩ := hB M
  have select (j : ℕ) : ∃ T ⊆ B j,
      (j ≤ M → (B j).card ≤ T.card * (j+1)^e) ∧
      ∀ i < j, ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ T, ∀ v ∈ T,
        b < a → v < u → a-b ≠ u-v := by
    by_cases hj : j ≤ M
    · obtain ⟨L, hL, hno⟩ := hpaths j hj
      let R (c : Fin (Nat.log 2 j + 1)) (v u : ℕ) :=
        v < u ∧ ∃ i < j, Nat.log 2 (j-i) = c.val ∧
          ∃ a ∈ B i, ∃ b ∈ B i, b < a ∧ a-b = u-v
      obtain ⟨T, hsub, hcard, hsafe⟩ := hthin (B j) _ L R hno
      refine ⟨T, hsub, fun _ => hcard.trans (Nat.mul_le_mul_left _ hL), ?_⟩
      intro i hij a ha b hb u hu v hv hba hvu heq
      have hlog : Nat.log 2 (j-i) ≤ Nat.log 2 j := Nat.log_mono_right (Nat.sub_le _ _)
      let c : Fin (Nat.log 2 j + 1) := ⟨_, Nat.lt_succ_of_le hlog⟩
      exact hsafe c v hv u hu ⟨hvu, i, hij, rfl, a, ha, b, hb, hba, heq⟩
    · refine ⟨∅, empty_subset _, fun h => (hj h).elim, ?_⟩
      simp
  choose T hsub hsize hsafe using select
  refine ⟨T, fun j => (hsub j).trans (hloc j),
    fun j => Set.IsSidon.subset (hsid j) (hsub j), ?_, ?_⟩
  · intro k hkJ hkM
    obtain ⟨j, hjk, hd⟩ := hdense k hkJ hkM
    refine ⟨j, hjk, ?_⟩
    have hc : (B j).card ≤ (T j).card * (k+1)^e :=
      (hsize j (hjk.le.trans hkM)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    calc
      2^k ≤ (B j).card^2 * (k+1)^d := hd
      _ ≤ ((T j).card * (k+1)^e)^2 * (k+1)^d :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
      _ = _ := by
        rw [mul_pow, ← pow_mul, Nat.mul_assoc, ← pow_add, Nat.mul_comm e 2, Nat.add_comm (2*e) d]
  · intro i j hij a ha b hb u hu v hv
    exact hsafe j i hij a (hsub i ha) b (hsub i hb) u hu v hv

/-- The remaining arithmetic input is the collision-path bound. -/
theorem of_banded_paths (h : H1) : OMA.R_Erdos1191_erdos_1191_parts_ii_R1.H1 :=
  main h path_caps_thinning

end OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1
