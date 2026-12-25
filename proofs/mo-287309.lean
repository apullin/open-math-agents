import OMAStatements.S_mo_287309

-- Problem: mo-287309
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_287309

private theorem witt_skew {p : ℕ} (x y : Fin p → ZMod p) (k : Fin p) :
    wittBracket p x y k = -wittBracket p y x k := by
  unfold wittBracket
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm i.val j.val]
  split <;> ring

-- A coordinate vector in the second slot selects one summand in the first.
private theorem top_pair {p : ℕ} (x : Fin p → ZMod p) (k i j : Fin p)
    (h : i.val + j.val = k.val + 1) :
    wittBracket p x (Pi.single j 1) k =
      ((j.val : ZMod p) - (i.val : ZMod p)) * x i := by
  unfold wittBracket
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [h]
    · intro a _ ha
      rw [if_neg (by omega)]
  · intro b _ hb
    simp [Pi.single_apply, hb]

-- The paired indices have distinct residues since their sum is odd.
private theorem pair_ne {p : ℕ} (hp : Odd p) (i j : Fin p) (h : i.val + j.val = p) :
    (j.val : ZMod p) - (i.val : ZMod p) ≠ 0 := by
  intro he
  have e := congrArg ZMod.val (sub_eq_zero.mp he)
  rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt i.isLt] at e
  obtain ⟨m, hm⟩ := hp
  omega

private theorem top_radical {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (k : Fin p) (hk : k.val + 1 = p) (c : ZMod p) (hc : c ≠ 0) (x : Fin p → ZMod p) :
    (∀ y, c * wittBracket p x y k = 0) ↔ ∀ i : Fin p, 0 < i.val → x i = 0 := by
  constructor
  · intro hx i hi
    let j : Fin p := ⟨p - i.val, by omega⟩
    have hij : i.val + j.val = p := by dsimp [j]; omega
    have hz := hx (Pi.single j 1)
    rw [top_pair x k i j (hij.trans hk.symm)] at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)).resolve_left
      (pair_ne hp i j hij)
  · intro hx y
    apply mul_eq_zero_of_right
    unfold wittBracket
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split
    · rw [hx i (by omega), mul_zero, zero_mul]
    · rfl

private theorem ker_rank {p : ℕ} [Fact p.Prime] (b : Fin p) (hb : b.val = 0)
    (B : (Fin p → ZMod p) →ₗ[ZMod p] (Fin p → ZMod p) →ₗ[ZMod p] ZMod p)
    (h : ∀ x, (∀ y, B x y = 0) ↔ ∀ i : Fin p, 0 < i.val → x i = 0) :
    Module.finrank (ZMod p) (LinearMap.ker B) = 1 := by
  let e : Fin p → ZMod p := Pi.single b 1
  have he : e ≠ 0 := by
    intro hz
    simpa [e] using congrFun hz b
  have hker : LinearMap.ker B = Submodule.span (ZMod p) {e} := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.ext_iff, Submodule.mem_span_singleton]
    change (∀ y, B x y = 0) ↔ ∃ a : ZMod p, a • e = x
    rw [h x]
    constructor
    · intro hx
      refine ⟨x b, ?_⟩
      funext i
      by_cases hi : i = b
      · subst i
        simp [e]
      · simp [e, Pi.single_apply, hi, hx i (by omega)]
    · rintro ⟨a, rfl⟩ i hi
      have hn : i ≠ b := by omega
      simp [e, Pi.single_apply, hn]
  rw [hker]
  exact finrank_span_singleton he

theorem OMA.solution : type_of% @OMA.S_mo_287309.main := by
  intro p inst hp c hc kTop kBot B
  have hodd := inst.out.odd_of_ne_two (by omega)
  have hrad : ∀ x, (∀ y, B x y = 0) ↔ ∀ i : Fin p, 0 < i.val → x i = 0 :=
    top_radical hodd kTop (by dsimp [kTop]; omega) c hc
  have hker := ker_rank kBot rfl B hrad
  have hrange : Module.finrank (ZMod p) (LinearMap.range B) = p - 1 := by
    have h := B.finrank_range_add_finrank_ker
    rw [hker, Module.finrank_pi, Fintype.card_fin] at h
    omega
  refine ⟨?_, hrad, hker, hrange, ?_, by rw [hrange]⟩
  · intro x y
    change c * wittBracket p x y kTop = -(c * wittBracket p y x kTop)
    rw [witt_skew x y, mul_neg]
  · rw [hrange]
    exact even_iff_two_dvd.mp (inst.out.even_sub_one (by omega))
