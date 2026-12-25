import OMAStatements.S_mo_492055
-- Problem: mo-492055
-- Credit: @apullin

open OMA.S_mo_492055

theorem mask_sum (X : ℕ → Bool) (n : ℕ) :
    prefixBits X n + prefixBits (fun i => !X i) n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixBits, prefixBits, pow_succ]
    cases X n <;> simp <;> omega

theorem mask_bit (X : ℕ → Bool) {k n : ℕ} (h : k < n) :
    (prefixBits X n).testBit k = X k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prefixBits]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · cases X n <;> simp [add_comm, Nat.testBit_two_pow_add_gt hlt, ih hlt]
    · have bound : prefixBits X k < 2 ^ k := by have := mask_sum X k; omega
      cases X k <;> simp [add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow bound]

theorem pow_two_prim : Primrec (fun n : ℕ => 2 ^ n : ℕ → ℕ) :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (.const 2) .id

theorem test_prim : Primrec₂ Nat.testBit := by
  have hd := Primrec.nat_div.comp (Primrec.fst (α := ℕ) (β := ℕ)) (pow_two_prim.comp .snd)
  exact ((Primrec.eq.comp (Primrec.nat_mod.comp hd (.const 2)) (.const 1)).decide).of_eq
    fun p => Nat.testBit_eq_decide_div_mod_eq.symm

-- The universal input codes a bit and a stage. Only a positive bit needs a witness.
def stageTest (g : ℕ × ℕ → Bool) (p : (ℕ × ℕ) × ℕ) : Bool :=
  bif p.2.testBit p.1.1.unpair.1 then g (p.1.1.unpair.1, p.1.2)
  else !g p.1.1.unpair

theorem stage_computable {g : ℕ × ℕ → Bool} (hg : Computable g) :
    Computable (stageTest g) := by
  have hu : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp .fst)
  have hk := Primrec.fst.comp hu
  exact Computable.cond (test_prim.comp .snd hk).to_comp
    (hg.comp (hk.pair (Primrec.snd.comp .fst)).to_comp)
    (Primrec.not.to_comp.comp (hg.comp hu.to_comp))

theorem stage_spec (g : ℕ × ℕ → Bool) (X : ℕ → Bool) :
    (∀ m, ∃ n, stageTest g ((m, n), prefixBits X (m + n + 1)) = true) ↔
    (∀ k, X k = true ↔ ∃ s, g (k, s) = true) := by
  have bit (m n : ℕ) :
      (prefixBits X (m + n + 1)).testBit m.unpair.1 = X m.unpair.1 :=
    mask_bit X (by have := Nat.unpair_left_le m; omega)
  simp only [stageTest, bit]
  constructor
  · intro h k
    constructor
    · intro hx
      simpa [hx] using h (Nat.pair k 0)
    · rintro ⟨s, hs⟩
      obtain ⟨n, hn⟩ := h (Nat.pair k s)
      cases hx : X k
      · simp [hx, hs] at hn
      · rfl
  · intro h m
    cases hx : X m.unpair.1 with
    | true =>
      obtain ⟨n, hn⟩ := (h _).mp hx
      exact ⟨n, hn⟩
    | false =>
      refine ⟨0, ?_⟩
      have hneg : g m.unpair ≠ true := fun hg => by
        have := (h m.unpair.1).mpr ⟨m.unpair.2, hg⟩
        simp [hx] at this
      simpa using hneg

def flipTest (R : (ℕ × ℕ) × ℕ → Bool) (p : (ℕ × ℕ) × ℕ) : Bool :=
  R (p.1, 2 ^ (p.1.1 + p.1.2 + 1) - 1 - p.2)

theorem flip_computable {R : (ℕ × ℕ) × ℕ → Bool} (hR : Computable R) :
    Computable (flipTest R) := by
  have hl : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1 + p.1.2 + 1) :=
    Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .fst))
  exact hR.comp (Primrec.fst.pair (Primrec.nat_sub.comp
    (Primrec.nat_sub.comp (pow_two_prim.comp hl) (.const 1)) .snd)).to_comp

theorem flip_spec (R : (ℕ × ℕ) × ℕ → Bool) (X : ℕ → Bool) (m n : ℕ) :
    flipTest R ((m, n), prefixBits X (m + n + 1)) =
      R ((m, n), prefixBits (fun i => !X i) (m + n + 1)) := by
  have h := mask_sum X (m + n + 1)
  simp only [flipTest]
  rw [← h, Nat.add_sub_cancel, Nat.add_sub_cancel_left]

theorem OMA.solution : type_of% @OMA.S_mo_492055.main := by
  intro IsPi02 hPi
  have ce (A : Set ℕ) (g : ℕ × ℕ → Bool) (hg : Computable g)
      (ha : ∀ k, k ∈ A ↔ ∃ s, g (k, s) = true) : IsPi02 A := by
    apply (hPi A).mpr
    refine ⟨stageTest g, stage_computable hg, fun X => ?_⟩
    simp only [stage_spec, ha]
  refine ⟨?_, ce, ?_, ?_⟩
  · intro A f hf ha
    apply ce A (fun p => f p.1) (hf.comp Computable.fst)
    intro k
    simpa using (ha k).symm
  · intro A hA
    obtain ⟨R, hR, hs⟩ := (hPi A).mp hA
    apply (hPi Aᶜ).mpr
    refine ⟨flipTest R, flip_computable hR, fun X => ?_⟩
    simp only [flip_spec, hs, Set.mem_compl_iff]
    apply forall_congr'
    intro k
    cases X k <;> simp
  · intro A B R hA hB
    classical
    have hb := (hB (fun k => decide (k ∈ A))).mp
      ((hA _).mpr (fun k => decide_eq_true_iff))
    ext k
    simpa using hb k
