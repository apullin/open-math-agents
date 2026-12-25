import OMAStatements.S_mo_259713

-- Problem: mo-259713
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Finset OMA.S_mo_259713

namespace CurveDegree

variable {α : Type*} [DecidableEq α] {s : Finset α} {d : α → ℚ}

lemma split_degree (hd : ∀ i ∈ s, d i ≤ 1) :
    (lcCount s d : ℚ) + ∑ i ∈ s.filter (fun i => d i < 1), d i = ∑ i ∈ s, d i := by
  unfold lcCount
  rw [← sum_boole, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rcases (hd i hi).eq_or_lt with h | h
  · simp [h]
  · simp [h, h.ne]

lemma two_fractional (hd : ∀ i ∈ s, 0 ≤ d i)
    (h : ∑ i ∈ s.filter (fun i => d i < 1), d i = 1) :
    2 ≤ (s.filter (fun i => 0 < d i ∧ d i < 1)).card := by
  let t := s.filter (fun i => 0 < d i ∧ d i < 1)
  have ht : ∑ i ∈ t, d i = 1 := by
    refine Eq.trans (sum_subset ?_ ?_) h
    · intro i hi
      obtain ⟨his, _, hil⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨his, hil⟩
    · intro i hi hnot
      obtain ⟨his, hil⟩ := mem_filter.mp hi
      exact (hd i his).eq_or_lt.resolve_right
        (fun hp => hnot (mem_filter.mpr ⟨his, hp, hil⟩)) |>.symm
  have hne : t.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    simp [he] at ht
  have hlt : ∑ i ∈ t, d i < ∑ _i ∈ t, (1 : ℚ) :=
    sum_lt_sum_of_nonempty hne fun _ hi => (mem_filter.mp hi).2.2
  rw [ht, sum_const, nsmul_eq_mul, mul_one] at hlt
  change 1 < t.card
  exact_mod_cast hlt

end CurveDegree

theorem OMA.solution : type_of% @OMA.S_mo_259713.main := by
  constructor
  · intro α inst g s d hd hdeg
    have hnon : ∀ i ∈ s, 0 ≤ d i := fun i hi => (hd i hi).1
    have hsplit := CurveDegree.split_degree (s := s) (d := d) (fun i hi => (hd i hi).2)
    have hfrac : ∀ i ∈ s.filter (fun i => d i < 1), 0 ≤ d i :=
      fun i hi => hnon i (mem_filter.mp hi).1
    have hbound : 2 * g + lcCount s d ≤ 2 := by
      have hq : 2 * (g : ℚ) + lcCount s d ≤ 2 := by
        linarith [sum_nonneg hfrac]
      exact_mod_cast hq
    refine ⟨by omega, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro hg
      have hg1 : g = 1 := by omega
      refine ⟨hg1, by omega, (sum_eq_zero_iff_of_nonneg hnon).mp ?_⟩
      rw [hg1] at hdeg
      norm_num at hdeg
      exact hdeg
    · intro hr
      omega
    · intro hr
      have hzero : ∀ i ∈ s.filter (fun i => d i < 1), d i = 0 := by
        apply (sum_eq_zero_iff_of_nonneg hfrac).mp
        rw [hr] at hsplit
        push_cast at hsplit
        linarith [Nat.cast_nonneg (α := ℚ) g, sum_nonneg hfrac]
      obtain ⟨p, q, hpq, he⟩ := card_eq_two.mp hr
      have hp := mem_filter.mp (show p ∈ s.filter (fun i => d i = 1) by rw [he]; simp)
      have hq := mem_filter.mp (show q ∈ s.filter (fun i => d i = 1) by rw [he]; simp)
      refine ⟨by omega, p, q, hp.1, hq.1, hpq, hp.2, hq.2, ?_⟩
      intro i hi hip hiq
      apply hzero i
      refine mem_filter.mpr ⟨hi, lt_of_le_of_ne (hd i hi).2 ?_⟩
      intro hone
      have hm : i ∈ s.filter (fun j => d j = 1) := mem_filter.mpr ⟨hi, hone⟩
      simp [he, hip, hiq] at hm
    · rintro ⟨_, p, q, hp, hq, hpq, hdp, hdq, _⟩
      have hlt : 1 < lcCount s d :=
        one_lt_card_iff.mpr ⟨p, q, mem_filter.mpr ⟨hp, hdp⟩, mem_filter.mpr ⟨hq, hdq⟩, hpq⟩
      omega
    · intro hr
      have hg : g = 0 := by omega
      have hf : ∑ i ∈ s.filter (fun i => d i < 1), d i = 1 := by
        rw [hg] at hdeg
        rw [hr] at hsplit
        norm_num at hdeg hsplit
        linarith
      exact ⟨hg, hf, CurveDegree.two_fractional hnon hf⟩
  · decide +kernel
