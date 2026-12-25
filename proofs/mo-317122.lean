import OMAStatements.S_mo_317122

-- Problem: mo-317122
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_317122 Finset

private theorem bochner {V : Type*} {d : ℕ} {adj : V → Finset V}
    {interior : Finset V} {u : V → Fin d → ℝ}
    (hu : IsHarmonicMap adj interior u) (v : V) (hv : v ∈ interior) :
    ∑ w ∈ adj v, (sqNorm (u w) - sqNorm (u v)) =
      ∑ w ∈ adj v, ∑ i, (u w i - u v i) ^ 2 := by
  simp only [sqNorm, ← sum_sub_distrib]
  rw [sum_comm, sum_comm (s := adj v)]
  refine sum_congr rfl fun i _ => ?_
  have expand (x y : ℝ) : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * y * (x - y) := by ring
  simp only [expand, sum_add_distrib, ← mul_sum, hu v hv i, mul_zero, add_zero]

private theorem max_along_path {V : Type*} {adj : V → Finset V}
    {interior : Finset V} {u : V → ℝ} {a b : V}
    (hu : IsHarmonicFn adj interior u) (hmax : ∀ x, u x ≤ u a)
    (hin : ∀ x, u x = u a → x ∈ interior)
    (path : Relation.ReflTransGen (fun x y => y ∈ adj x) a b) :
    u b = u a := by
  induction path with
  | refl => rfl
  | @tail x y _ hxy ih =>
    have hn : ∀ z ∈ adj x, u z - u x ≤ 0 :=
      fun z _ => sub_nonpos.mpr ((hmax z).trans_eq ih.symm)
    have hz := (sum_eq_zero_iff_of_nonpos hn).mp (hu x (hin x ih)) y hxy
    exact (sub_eq_zero.mp hz).trans ih

theorem OMA.solution : type_of% @OMA.S_mo_317122.main := by
  refine ⟨fun _ _ _ hu => bochner hu, ?_, ?_⟩
  · intro V d adj interior u hu v hv hmax w hw
    have hle : ∑ z ∈ adj v, (sqNorm (u z) - sqNorm (u v)) ≤ 0 :=
      sum_nonpos fun z hz => sub_nonpos.mpr (hmax z hz)
    rw [bochner hu v hv] at hle
    funext i
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact le_antisymm (calc
      (u w i - u v i) ^ 2 ≤ ∑ j, (u w j - u v j) ^ 2 :=
        single_le_sum (fun j _ => sq_nonneg (u w j - u v j)) (mem_univ i)
      _ ≤ ∑ z ∈ adj v, ∑ j, (u z j - u v j) ^ 2 :=
        single_le_sum (fun z _ => sum_nonneg fun j _ => sq_nonneg (u z j - u v j)) hw
      _ ≤ 0 := hle) (sq_nonneg _)
  · intro V _ _ adj interior u M hu reach bound v
    obtain ⟨a, _, ha⟩ := exists_max_image univ u ⟨v, mem_univ v⟩
    apply (ha v (mem_univ v)).trans
    by_contra h
    have hin : ∀ x, u x = u a → x ∈ interior := by
      intro x hx
      by_contra hout
      exact h (hx ▸ bound x hout)
    obtain ⟨b, hb, path⟩ := reach a (hin a rfl)
    exact hb (hin b (max_along_path hu (fun x => ha x (mem_univ x)) hin path))
