import OMAStatements.S_arxiv_2207_08754

-- Problem: arxiv-2207.08754
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- The rank constructions and maximal-section argument follow Carl, Schlicht
-- and Welch, arXiv:2207.08754, Section 2.

open OMA.S_arxiv_2207_08754

namespace RankProof
theorem project (x y : Cantor) : fst (pair x y) = x := by
  funext n
  simp [fst, pair]

theorem recover (p : Cantor) : pair (fst p) (snd p) = p := by
  funext n
  simp only [pair, fst, snd]
  split <;> congr 1 <;> omega

theorem pair_cont {f g : Cantor → Cantor} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => pair (f x) (g x)) := by
  apply continuous_pi
  intro n
  unfold pair
  split
  · exact (continuous_apply _).comp hf
  · exact (continuous_apply _).comp hg

theorem cons_cont (b : Bool) : Continuous (cons b) := by
  apply continuous_pi
  rintro (_ | n)
  · exact continuous_const
  · exact continuous_apply n

theorem fst_cont : Continuous fst := continuous_pi fun n => continuous_apply (2 * n)

theorem snd_cont : Continuous snd := continuous_pi fun n => continuous_apply (2 * n + 1)

variable {Γ : Set (Set Cantor)} {A : Set Cantor} (r : GammaRank Γ A)

-- Put the outside class exactly at the order type of the quotient.
noncomputable def level (x : Cantor) : Ordinal := by
  classical
  exact if h : x ∈ A then
    Ordinal.typein (pwoQuotLt A r.le r.pwo) (Quotient.mk _ ⟨x, h⟩)
  else pwoLength A r.le r.pwo

theorem outside {x : Cantor} (h : x ∉ A) :
    level r x = pwoLength A r.le r.pwo := by
  simp [level, h]

theorem inside {x : Cantor} (h : x ∈ A) :
    level r x < pwoLength A r.le r.pwo := by
  rw [level, dif_pos h]
  exact Ordinal.typein_lt_type _ _

theorem le_iff {x y : Cantor} (hx : x ∈ A) (hy : y ∈ A) :
    level r x ≤ level r y ↔ r.le x y := by
  rw [level, level, dif_pos hx, dif_pos hy, Ordinal.typein_le_typein]
  change (¬ (r.le y x ∧ ¬ r.le x y)) ↔ r.le x y
  have := r.pwo.total_on x hx y hy
  tauto

theorem lt_iff {x y : Cantor} (hx : x ∈ A) (hy : y ∈ A) :
    level r x < level r y ↔ r.le x y ∧ ¬ r.le y x := by
  rw [lt_iff_le_not_ge, le_iff r hx hy, le_iff r hy hx]

def weak : Set Cantor := {p | fst p ∈ A ∧ p ∈ r.sqLeSet}

def strict : Set Cantor := {p | fst p ∈ A ∧ p ∈ r.sqLtSet}

theorem weak_mem (h : IsPointclass Γ) : weak r ∈ Γ :=
  h.inter_mem (h.preimage_continuous fst_cont r.mem_A) r.sqLe_mem

theorem strict_mem (h : IsPointclass Γ) : strict r ∈ Γ :=
  h.inter_mem (h.preimage_continuous fst_cont r.mem_A) r.sqLt_mem

theorem weak_pair (x y : Cantor) :
    pair x y ∈ weak r ↔ x ∈ A ∧ ((y ∈ A ∧ r.le x y) ∨ y ∉ A) := by
  simp only [weak, Set.mem_setOf_eq, project]
  by_cases hy : y ∈ A
  · simp [hy, r.left_agree_le y hy]
  · simp [hy]
    exact fun hx => r.overspill_le x hx y hy

theorem strict_pair (x y : Cantor) :
    pair x y ∈ strict r ↔ x ∈ A ∧ ((y ∈ A ∧ r.le x y ∧ ¬ r.le y x) ∨ y ∉ A) := by
  simp only [strict, Set.mem_setOf_eq, project]
  by_cases hy : y ∈ A
  · simp [hy, r.left_agree_lt y hy]
  · simp [hy]
    exact fun hx => r.overspill_lt x hx y hy

theorem weak_level (x y : Cantor) :
    pair x y ∈ weak r ↔ x ∈ A ∧ level r x ≤ level r y := by
  rw [weak_pair]
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A
    · simp [hy, le_iff r hx hy]
    · simp [hy, outside r hy, (inside r hx).le]
  · simp [hx]

theorem strict_level (x y : Cantor) :
    pair x y ∈ strict r ↔ level r x < level r y := by
  rw [strict_pair]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp [hx, hy, lt_iff r hx hy]
  · simp [hx, hy, outside r hy, inside r hx]
  · simp [hx, outside r hx, not_lt_of_ge (inside r hy).le]
  · simp [hx, outside r hx, outside r hy]

theorem extend :
    IsPrewellorderOn Set.univ (fun x y => pair y x ∉ strict r) := by
  have he : (fun x y => pair y x ∉ strict r) = (fun x y => level r x ≤ level r y) := by
    funext x y
    exact propext ((not_congr (strict_level r y x)).trans not_lt)
  rw [he]
  refine ⟨fun _ _ => le_rfl, fun _ _ _ _ _ _ => le_trans, fun _ _ _ _ => le_total _ _, ?_⟩
  apply (InvImage.wf (fun x : (Set.univ : Set Cantor) => level r x.val) Ordinal.lt_wf).mono
  exact fun _ _ h => lt_iff_le_not_ge.mpr h

theorem length_limit (h : IsPointclass Γ) (hn : Aᶜ ∉ Γ) :
    Order.IsSuccLimit (pwoLength A r.le r.pwo) := by
  rw [Order.isSuccLimit_iff_of_orderBot, Order.isSuccPrelimit_iff_succ_lt]
  constructor
  · have ha : A.Nonempty := by
      by_contra he
      apply hn
      simpa [Set.not_nonempty_iff_eq_empty.mp he] using h.univ_mem
    obtain ⟨x, hx⟩ := ha
    exact ne_bot_of_gt (inside r hx)
  intro a ha
  obtain ⟨q, hq⟩ := Ordinal.typein_surj (pwoQuotLt A r.le r.pwo) ha
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  have he : level r y.val = a := by
    rw [level, dif_pos y.property]
    exact hq
  by_contra hlast
  apply hn
  have hs : Aᶜ = (fun x => pair y.val x) ⁻¹' strict r := by
    ext x
    rw [Set.mem_compl_iff, Set.mem_preimage, strict_level, he]
    constructor
    · intro hx
      rw [outside r hx]
      exact ha
    · intro hx hin
      exact hlast ((Order.succ_le_of_lt hx).trans_lt (inside r hin))
  rw [hs]
  exact h.preimage_continuous (pair_cont continuous_const continuous_id) (strict_mem r h)

theorem reduction (h : IsPointclass Γ) (hr : HasRankProperty Γ) :
    HasReductionProperty Γ := by
  intro S hS T hT
  let C := {x : Cantor | (x 0 = false ∧ tail x ∈ S) ∨ (x 0 = true ∧ tail x ∈ T)}
  obtain ⟨s⟩ := hr C (h.clopen_sum_mem hS hT)
  have left (x : Cantor) : cons false x ∈ C ↔ x ∈ S := by
    simp [C, cons]
    rfl
  have right (x : Cantor) : cons true x ∈ C ↔ x ∈ T := by
    simp [C, cons]
    rfl
  let U := (fun x => pair (cons false x) (cons true x)) ⁻¹' weak s
  let V := (fun x => pair (cons true x) (cons false x)) ⁻¹' strict s
  have hu (x : Cantor) : x ∈ U ↔ x ∈ S ∧
      level s (cons false x) ≤ level s (cons true x) := by
    simp only [U, Set.mem_preimage, weak_level, left]
  have hv (x : Cantor) : x ∈ V ↔ level s (cons true x) < level s (cons false x) :=
    strict_level s _ _
  have subU : U ⊆ S := fun x hx => ((hu x).mp hx).1
  have subV : V ⊆ T := fun x hx => (right x).mp ((strict_pair s _ _).mp hx).1
  refine ⟨U, h.preimage_continuous (pair_cont (cons_cont false) (cons_cont true))
    (weak_mem s h), V, h.preimage_continuous (pair_cont (cons_cont true) (cons_cont false))
    (strict_mem s h), subU, subV, Set.disjoint_left.mpr ?_,
    Set.Subset.antisymm (Set.union_subset_union subU subV) ?_⟩
  · intro x hx hy
    exact not_lt_of_ge ((hu x).mp hx).2 ((hv x).mp hy)
  · intro x hx
    rw [Set.mem_union, hu, hv]
    rcases le_or_gt (level s (cons false x)) (level s (cons true x)) with hle | hlt
    · left
      refine ⟨?_, hle⟩
      rcases hx with hxs | hxt
      · exact hxs
      · by_contra hxs
        rw [outside s (mt (left x).mp hxs)] at hle
        exact (inside s ((right x).mpr hxt)).not_ge hle
    · exact Or.inr hlt

end RankProof

open RankProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08754.main := by
  intro Γ h
  refine ⟨?_, reduction h, fun _ r => length_limit r h⟩
  intro A r
  have ext_iff (x y : Cantor) : pair y x ∉ strict r ↔ level r x ≤ level r y :=
    (not_congr (strict_level r y x)).trans not_lt
  refine ⟨weak_mem r h, strict_mem r h, weak_pair r, strict_pair r,
    ?_, ?_, ?_, ?_, ?_, ?_, extend r, ?_, ?_, ?_, ?_⟩
  · intro x y z hxy hyz
    obtain ⟨hx, hle⟩ := (weak_level r x y).mp hxy
    exact (weak_level r x z).mpr ⟨hx, hle.trans ((weak_level r y z).mp hyz).2⟩
  · intro x y z hxy hyz
    exact (strict_level r x z).mpr
      (((strict_level r x y).mp hxy).trans ((strict_level r y z).mp hyz))
  · intro p
    rw [← recover p]
    intro hp
    exact (weak_level r _ _).mpr
      ⟨((strict_pair r _ _).mp hp).1, ((strict_level r _ _).mp hp).le⟩
  · intro y hy x
    exact (weak_pair r x y).trans (by simp [hy])
  · intro y hy x
    exact (strict_pair r x y).trans (by simp [hy])
  · intro x hx y hy
    exact ⟨(weak_pair r x y).mpr ⟨hx, Or.inr hy⟩,
      (strict_pair r x y).mpr ⟨hx, Or.inr hy⟩⟩
  · intro x hx y hy
    exact (ext_iff x y).trans (le_iff r hx hy)
  · intro x hx y hy
    have hlt : level r x < level r y := (outside r hy).symm ▸ inside r hx
    exact ⟨(ext_iff x y).mpr hlt.le, fun he => hlt.not_ge ((ext_iff y x).mp he)⟩
  · intro x hx y hy
    have he := (outside r hx).trans (outside r hy).symm
    exact ⟨(ext_iff x y).mpr he.le, (ext_iff y x).mpr he.ge⟩
  · change {p : Cantor | ¬ pair (snd p) (fst p) ∉ strict r} ∈ Γ
    simp only [not_not]
    exact h.preimage_continuous (pair_cont snd_cont fst_cont) (strict_mem r h)

