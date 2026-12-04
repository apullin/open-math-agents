import OMAReductions.R_LatinSquare_numTransversalsZn_R1_H1_R1
import Mathlib

/-!
Eberhard, Manners and Mrazović, Additive triples of bijections, or the toroidal
semiqueens problem, JEMS 21 (2019), Theorem 1.2, arXiv:1510.05987v3.

The Fourier identity reduces the count to a sum over frequency vectors.
The large and medium entropy bounds leave only vectors close to a constant.
For small support the merger recurrence and a weighted Parseval identity give
a geometric envelope. The fixed-support limits count pairs of coordinates.
-/

namespace CyclicCompleteMapping

open Asymptotics Filter
open scoped Topology

abbrev Complete (α : Type*) [Add α] :=
  {σ : Equiv.Perm α // Function.Bijective fun x ↦ x + σ x}

abbrev OddAtTop : Filter ℕ := atTop ⊓ principal {n : ℕ | Odd n}

theorem oddAtTop_pos : ∀ᶠ n : ℕ in OddAtTop, 0 < n :=
  (eventually_gt_atTop 0).filter_mono inf_le_left

private theorem isEquivalent_mul_iff_tendsto {α : Type*} {l : Filter α}
    {f d : α → ℝ} {c : ℝ} (hc : c ≠ 0) (hd : ∀ᶠ n in l, d n ≠ 0) :
    f ~[l] (fun n ↦ c * d n) ↔ Tendsto (fun n ↦ f n / d n) l (𝓝 c) := by
  rw [isEquivalent_iff_tendsto_one (hd.mono fun _ h ↦ mul_ne_zero hc h)]
  simp only [Pi.div_def]
  constructor
  · intro h
    have h' : Tendsto (fun n ↦ f n / (c * d n) * c) l (𝓝 c) := by
      simpa only [one_mul] using h.mul_const c
    refine h'.congr' ?_
    filter_upwards [hd] with n hn
    field_simp [hc, hn]
  · intro h
    have h' := h.div_const c
    rw [div_self hc] at h'
    exact h'.congr fun n ↦ by simp only [div_div, mul_comm]

noncomputable def factorialScale (p n : ℕ) : ℝ :=
  (n.factorial : ℝ) ^ p / (n : ℝ) ^ (n - 1)

theorem factorialScale_pos (p : ℕ) {n : ℕ} (hn : 0 < n) : 0 < factorialScale p n := by
  unfold factorialScale
  positivity

theorem target_iff_ratio : OMA.R_LatinSquare_numTransversalsZn_R1_H1_R1.H1 ↔
    Tendsto (fun n ↦ (Nat.card (Complete (ZMod n)) : ℝ) / factorialScale 2 n)
      OddAtTop (𝓝 (Real.exp (-(1 / 2)))) := by
  unfold OMA.R_LatinSquare_numTransversalsZn_R1_H1_R1.H1
  simp_rw [mul_div_assoc]
  exact isEquivalent_mul_iff_tendsto (Real.exp_ne_zero _)
    (oddAtTop_pos.mono fun _ h ↦ (factorialScale_pos 2 h).ne')

section Sparse

open scoped BigOperators

/-- The unnormalized Fourier coefficient on injective tuples. -/
noncomputable def sparseSum {n m : ℕ} [NeZero n] (χ : Fin m → ZMod n) : ℂ :=
  ∑ x : Fin m ↪ ZMod n, ZMod.stdAddChar (∑ i, χ i * x i)

private theorem char_sum_zero {n : ℕ} [NeZero n] {r : ZMod n} (hr : r ≠ 0) :
    ∑ a : ZMod n, ZMod.stdAddChar (r * a) = 0 := by
  simpa only [AddChar.mulShift_apply] using
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hr)

private theorem sum_update_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x χ : ι → R) (i : ι) (r : R) :
    ∑ j, Function.update χ i (χ i + r) j * x j = r * x i + ∑ j, χ j * x j := by
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ (fun j ↦ Function.update χ i (χ i + r) j * x j) hi,
    ← Finset.sum_erase_add _ (fun j ↦ χ j * x j) hi]
  have hoff : ∑ j ∈ Finset.univ.erase i, Function.update χ i (χ i + r) j * x j =
      ∑ j ∈ Finset.univ.erase i, χ j * x j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hoff, Function.update_self, add_mul]
  ac_rfl

/-- Split an injective tuple into its tail and a value outside the image of that tail. -/
theorem sparseSum_cons_split {n m : ℕ} [NeZero n] (r : ZMod n) (χ : Fin m → ZMod n) :
    sparseSum (Fin.cons r χ) =
      ∑ x : Fin m ↪ ZMod n, ∑ a : {a : ZMod n // a ∉ Set.range x},
        ZMod.stdAddChar (r * a.val + ∑ i, χ i * x i) := by
  classical
  rw [sparseSum, ← Fintype.sum_sigma']
  refine Fintype.sum_equiv (Equiv.embeddingFinSucc m _) _ _ fun y ↦ ?_
  simp [Fin.sum_univ_succ, Function.comp_def]

/-- Eberhard–Manners–Mrazović, arXiv:1510.05987v3, §5: a nonzero frequency
can be removed by summing its mergers with the other coordinates. -/
theorem sparseSum_cons {n m : ℕ} [NeZero n] {r : ZMod n} (hr : r ≠ 0)
    (χ : Fin m → ZMod n) :
    sparseSum (Fin.cons r χ) = -∑ i : Fin m, sparseSum (Function.update χ i (χ i + r)) := by
  classical
  let Q (x : Fin m ↪ ZMod n) (a : ZMod n) : ℂ :=
    ZMod.stdAddChar (r * a + ∑ i, χ i * x i)
  have comp (x : Fin m ↪ ZMod n) :
      (∑ a : {a : ZMod n // a ∉ Set.range x}, Q x a.val) = -∑ i : Fin m, Q x (x i) := by
    have full : ∑ a : ZMod n, Q x a = 0 := by
      simp only [Q, AddChar.map_add_eq_mul, ← Finset.sum_mul, char_sum_zero hr, zero_mul]
    let : Fintype {a : ZMod n // a ∈ Set.range x} :=
      Subtype.fintype (fun a ↦ a ∈ Set.range x)
    have he : (∑ i : Fin m, Q x (x i)) = ∑ a : {a : ZMod n // a ∈ Set.range x}, Q x a.val :=
      Fintype.sum_equiv x.toEquivRange _ _ (fun _ ↦ rfl)
    have h : (∑ a : {a : ZMod n // a ∈ Set.range x}, Q x a.val) +
        (∑ a : {a : ZMod n // a ∉ Set.range x}, Q x a.val) = ∑ a : ZMod n, Q x a :=
      Fintype.sum_subtype_add_sum_subtype (fun a ↦ a ∈ Set.range x) (Q x)
    rw [full, ← he] at h
    exact eq_neg_of_add_eq_zero_right h
  calc
    sparseSum (Fin.cons r χ) =
        ∑ x : Fin m ↪ ZMod n, ∑ a : {a : ZMod n // a ∉ Set.range x}, Q x a.val := by
      exact sparseSum_cons_split r χ
    _ = -(∑ x : Fin m ↪ ZMod n, ∑ i : Fin m, Q x (x i)) := by
      simp_rw [comp, Finset.sum_neg_distrib]
    _ = -∑ i : Fin m, sparseSum (Function.update χ i (χ i + r)) := by
      unfold sparseSum
      rw [Finset.sum_comm]
      simp only [sum_update_mul, Q]

theorem sparseSum_zero_cons {n m : ℕ} [NeZero n] (χ : Fin m → ZMod n) :
    sparseSum (Fin.cons 0 χ) = ((n - m : ℕ) : ℂ) * sparseSum χ := by
  classical
  rw [sparseSum_cons_split, sparseSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [zero_mul, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card {a : ZMod n // a ∉ Set.range x} = n - m := by
    have h := Fintype.card_compl_set (Set.range x)
    rw [Fintype.card_range x, ZMod.card, Fintype.card_fin] at h
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (show
      {a : ZMod n // a ∉ Set.range x} ≃ ↥((Set.range x)ᶜ) from
        Equiv.subtypeEquivRight (fun _ ↦ Iff.rfl))]
    simpa only [← Nat.card_eq_fintype_card] using h
  rw [hcard]

theorem sparseSum_empty {n : ℕ} [NeZero n] (χ : Fin 0 → ZMod n) : sparseSum χ = 1 := by
  classical
  simp [sparseSum]

theorem sparseSum_two {n : ℕ} [NeZero n] {r : ZMod n} (hr : r ≠ 0) (s : ZMod n)
    (χ : Fin 0 → ZMod n) :
    sparseSum (Fin.cons r (Fin.cons s χ)) = if s + r = 0 then -(n : ℂ) else 0 := by
  rw [sparseSum_cons hr, Fin.sum_univ_one]
  simp only [Fin.cons_zero]
  have hupdate : Function.update (Fin.cons s χ) (0 : Fin 1) (s + r) =
      Fin.cons (α := fun _ : Fin 1 ↦ ZMod n) (s + r) χ := by
    funext i
    have : i = 0 := Fin.ext (by have := i.isLt; omega)
    simp [this]
  rw [hupdate]
  by_cases h : s + r = 0
  · rw [if_pos h, h, sparseSum_zero_cons, sparseSum_empty]
    simp
  · rw [if_neg h, sparseSum_cons h]
    simp

end Sparse

section SignedInversion

open Equiv.Perm
open scoped BigOperators
open scoped Classical

/-- The sign sum of the stabilizer of a tuple is its injectivity indicator. -/
theorem sum_sign_stabilizer {ι G : Type*} [Fintype ι] [DecidableEq ι] (x : ι → G) :
    (∑ τ : Equiv.Perm ι, if x ∘ τ = x then (τ.sign : ℤ) else 0) =
      if Function.Injective x then 1 else 0 := by
  classical
  let F (τ : Equiv.Perm ι) : ℤ := if x ∘ τ = x then (τ.sign : ℤ) else 0
  change (∑ τ, F τ) = _
  by_cases hx : Function.Injective x
  · rw [if_pos hx, Finset.sum_eq_single (1 : Equiv.Perm ι)]
    · simp [F]
    · intro τ _ hτ
      refine if_neg (fun h ↦ hτ (Equiv.ext fun i ↦ ?_))
      exact hx (congrFun h i)
    · simp
  · rw [if_neg hx]
    obtain ⟨i, j, hij, hn⟩ := Function.not_injective_iff.mp hx
    let e := Equiv.swap i j
    have he : x ∘ e = x := by
      funext k
      change x (Equiv.swap i j k) = x k
      by_cases hki : k = i
      · subst k
        simpa using hij.symm
      by_cases hkj : k = j
      · subst k
        simpa using hij
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hsign : e.sign = -1 := sign_swap hn
    have hmul (τ : Equiv.Perm ι) : F (e * τ) = -F τ := by
      have hcomp : x ∘ (e * τ : Equiv.Perm ι) = x ∘ τ :=
        congrArg (fun f : ι → G ↦ f ∘ τ) he
      simp only [F, hcomp, map_mul, hsign, Units.val_mul]
      split <;> simp_all
    have htotal : (∑ τ, F τ) = -(∑ τ, F τ) := calc
      _ = ∑ τ, F (e * τ) := (Equiv.sum_comp (Equiv.mulLeft e) F).symm
      _ = _ := by simp_rw [hmul, Finset.sum_neg_distrib]
    omega

/-- Signed inversion for injective tuples, using permutations instead of set partitions. -/
theorem sum_injective_eq_sum_stabilizers {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype G] (F : (ι → G) → ℂ) :
    (∑ x : ι ↪ G, F x) =
      ∑ τ : Equiv.Perm ι, ((τ.sign : ℤ) : ℂ) *
        ∑ x : ι → G, if x ∘ τ = x then F x else 0 := by
  classical
  calc
    _ = ∑ x : ι → G, if Function.Injective x then F x else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
      exact Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding ι G).symm _ _ (fun _ ↦ rfl)
    _ = ∑ x : ι → G,
        ((∑ τ : Equiv.Perm ι, if x ∘ τ = x then (τ.sign : ℤ) else 0 : ℤ) : ℂ) * F x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sum_sign_stabilizer]
      split <;> simp_all
    _ = _ := by
      push_cast
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split <;> simp_all

abbrev CycleClasses {ι : Type*} (τ : Equiv.Perm ι) := Quotient (SameCycle.setoid τ)

def cycleClass {ι : Type*} (τ : Equiv.Perm ι) (i : ι) : CycleClasses τ := Quotient.mk _ i

private theorem cycleClass_apply {ι : Type*} (τ : Equiv.Perm ι) (i : ι) :
    cycleClass τ (τ i) = cycleClass τ i :=
  (Quotient.sound (s := SameCycle.setoid τ) ⟨1, by simp⟩).symm

/-- A tuple fixed by a permutation is precisely a labeling of its cycles. -/
def cycleLabeling {ι G : Type*} [Finite ι] (τ : Equiv.Perm ι) :
    (CycleClasses τ → G) ≃ {x : ι → G // x ∘ τ = x} where
  toFun f := ⟨fun i ↦ f (cycleClass τ i), funext fun i ↦ congrArg f (cycleClass_apply τ i)⟩
  invFun x := Quotient.lift x.val (by
    intro i j hij
    obtain ⟨k, hk⟩ := (show τ.SameCycle i j from hij).exists_nat_pow_eq
    rw [← hk]
    clear hk hij
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (congrFun x.property ((τ ^ k) i)).symm)
  left_inv f := funext fun b ↦ Quotient.inductionOn b (fun _ ↦ rfl)
  right_inv x := Subtype.ext rfl

theorem sum_fixed_tuple_eq_sum_cycle_labelings {ι G : Type*} [Fintype ι] [DecidableEq ι] [Fintype G]
    (τ : Equiv.Perm ι) (F : (ι → G) → ℂ) :
    (∑ x : ι → G, if x ∘ τ = x then F x else 0) =
      ∑ f : CycleClasses τ → G, F (f ∘ cycleClass τ) := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact (Fintype.sum_equiv (cycleLabeling τ) _ _ (fun _ ↦ rfl)).symm

noncomputable def cycleWeight {n : ℕ} {ι : Type*} [Fintype ι] (τ : Equiv.Perm ι)
    (χ : ι → ZMod n) (b : CycleClasses τ) : ZMod n :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ cycleClass τ i = b), χ i

private theorem char_sum_eq_prod {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι) (a : ι → ZMod n) :
    ZMod.stdAddChar (∑ i ∈ s, a i) = ∏ i ∈ s, ZMod.stdAddChar (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, AddChar.map_add_eq_mul]

private theorem sum_labeling_char {n : ℕ} [NeZero n] {ι B : Type*} [Fintype ι] [Fintype B]
    [DecidableEq ι] [DecidableEq B]
    (p : ι → B) (χ : ι → ZMod n) :
    let w (b : B) := ∑ i ∈ Finset.univ.filter (fun i ↦ p i = b), χ i
    (∑ f : B → ZMod n, ZMod.stdAddChar (∑ i, χ i * f (p i))) =
      if ∀ b, w b = 0 then (n : ℂ) ^ Fintype.card B else 0 := by
  dsimp only
  let w (b : B) := ∑ i ∈ Finset.univ.filter (fun i ↦ p i = b), χ i
  change _ = if ∀ b, w b = 0 then _ else _
  have group (f : B → ZMod n) : (∑ i, χ i * f (p i)) = ∑ b, w b * f b := calc
    _ = ∑ b : B, ∑ i ∈ Finset.univ.filter (fun i ↦ p i = b), χ i * f (p i) :=
      (Finset.sum_fiberwise Finset.univ p _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp [w]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
  simp_rw [group, char_sum_eq_prod]
  rw [← Fintype.prod_sum (fun b t ↦ ZMod.stdAddChar (w b * t))]
  by_cases h : ∀ b, w b = 0
  · simp [h, ZMod.card]
  · obtain ⟨b, hb⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (char_sum_zero hb)

/-- The sparse coefficient is a signed sum over cycle partitions whose block sums vanish.
This is a permutation form of the partition formula in arXiv:1510.05987v3, §3. -/
theorem sparseSum_eq_sum_permutations {n m : ℕ} [NeZero n] (χ : Fin m → ZMod n) :
    sparseSum χ = ∑ τ : Equiv.Perm (Fin m), ((τ.sign : ℤ) : ℂ) *
      if ∀ b, cycleWeight τ χ b = 0 then (n : ℂ) ^ Fintype.card (CycleClasses τ) else 0 := by
  classical
  unfold sparseSum
  rw [sum_injective_eq_sum_stabilizers (fun x ↦ ZMod.stdAddChar (∑ i, χ i * x i))]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (fun z : ℂ ↦ ((τ.sign : ℤ) : ℂ) * z) ?_
  calc
    _ = ∑ f : CycleClasses τ → ZMod n, ZMod.stdAddChar (∑ i, χ i * f (cycleClass τ i)) :=
      sum_fixed_tuple_eq_sum_cycle_labelings τ (fun x ↦ ZMod.stdAddChar (∑ i, χ i * x i))
    _ = _ := sum_labeling_char (cycleClass τ) χ

end SignedInversion

section CycleConstraints

open scoped BigOperators Classical

/-- The additive map that sums the weights in each fiber of a map. -/
noncomputable def sumFibers {ι B G : Type*} [Fintype ι] [AddCommMonoid G] (p : ι → B) :
    (ι → G) →+ (B → G) where
  toFun χ b := ∑ i ∈ Finset.univ.filter (fun i ↦ p i = b), χ i
  map_zero' := by ext; simp
  map_add' χ ψ := by ext; simp [Finset.sum_add_distrib]

theorem sumFibers_surjective {ι B G : Type*} [Fintype ι] [AddCommMonoid G] {p : ι → B}
    (hp : Function.Surjective p) : Function.Surjective (sumFibers (G := G) p) := by
  intro f
  refine ⟨fun i ↦ if i = Function.surjInv hp (p i) then f (p i) else 0, ?_⟩
  funext b
  change (∑ i ∈ Finset.univ.filter (fun i ↦ p i = b),
    if i = Function.surjInv hp (p i) then f (p i) else 0) = f b
  rw [Finset.sum_eq_single (Function.surjInv hp b)]
  · simp [Function.surjInv_eq hp b]
  · intro i hi hne
    simp [(Finset.mem_filter.mp hi).2, hne]
  · simp [Function.surjInv_eq hp b]

/-- A vanishing sum condition on each nonempty fiber leaves exactly one free
coordinate fewer per fiber. -/
theorem card_sumFibers_ker {ι B : Type*} [Fintype ι] [Fintype B] {p : ι → B}
    (hp : Function.Surjective p) {n : ℕ} [NeZero n] :
    Nat.card (sumFibers (G := ZMod n) p).ker = n ^ (Nat.card ι - Nat.card B) := by
  let f := sumFibers (G := ZMod n) p
  change Nat.card f.ker = _
  have h := f.ker.index_mul_card
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (sumFibers_surjective hp),
    AddSubgroup.card_top] at h
  simp only [Nat.card_fun, Nat.card_zmod] at h
  have hle : Nat.card B ≤ Nat.card ι := Nat.card_le_card_of_surjective p hp
  apply mul_left_cancel₀ (pow_ne_zero (Nat.card B) (NeZero.ne n))
  rwa [← pow_add, Nat.add_sub_of_le hle]

theorem cycleClass_surjective {ι : Type*} (τ : Equiv.Perm ι) :
    Function.Surjective (cycleClass τ) := fun b ↦ Quotient.inductionOn b (fun i ↦ ⟨i, rfl⟩)

theorem card_cycleWeight_zero {n m : ℕ} [NeZero n] (τ : Equiv.Perm (Fin m)) :
    Nat.card {χ : Fin m → ZMod n // ∀ b, cycleWeight τ χ b = 0} =
      n ^ (m - Nat.card (CycleClasses τ)) := by
  let f := sumFibers (G := ZMod n) (cycleClass τ)
  have hform (χ : Fin m → ZMod n) (b : CycleClasses τ) : f χ b = cycleWeight τ χ b := by
    simp only [f, sumFibers, cycleWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    apply Finset.sum_congr
    · ext i
      simp
    · intro _ _
      rfl
  have e : {χ : Fin m → ZMod n // ∀ b, cycleWeight τ χ b = 0} ≃ f.ker :=
    Equiv.subtypeEquivRight fun χ ↦ by
      rw [AddMonoidHom.mem_ker, funext_iff]
      simp only [hform, Pi.zero_apply]
  rw [Nat.card_congr e, card_sumFibers_ker (cycleClass_surjective τ), Nat.card_fin]

theorem two_mul_card_cycles_le {n m : ℕ} [NeZero n] {τ : Equiv.Perm (Fin m)}
    {χ : Fin m → ZMod n} (hnz : ∀ i, χ i ≠ 0) (hχ : ∀ b, cycleWeight τ χ b = 0) :
    2 * Fintype.card (CycleClasses τ) ≤ m := by
  have hb (b : CycleClasses τ) :
      2 ≤ (Finset.univ.filter (fun i ↦ cycleClass τ i = b)).card := by
    obtain ⟨i, hi⟩ := cycleClass_surjective τ b
    let s := Finset.univ.filter (fun i ↦ cycleClass τ i = b)
    change 2 ≤ s.card
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, by simp [s, hi]⟩
    by_contra! hlt
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    apply hnz j
    have h := hχ b
    change (∑ i ∈ s, χ i) = 0 at h
    simpa [hj] using h
  calc
    _ = ∑ _b : CycleClasses τ, (2 : ℕ) := by simp [mul_comm]
    _ ≤ ∑ b : CycleClasses τ, (Finset.univ.filter (fun i ↦ cycleClass τ i = b)).card :=
      Finset.sum_le_sum fun b _ ↦ hb b
    _ = m := by
      simp_rw [Finset.card_eq_sum_ones]
      rw [Finset.sum_fiberwise]
      simp

end CycleConstraints

section Antipodal

open scoped Classical

/-- Choosing a least frequent opposite makes at most half the mergers in
`sparseSum_cons` lose two nonzero coordinates. The disjointness uses no 2-torsion. -/
theorem exists_opposite_count_le_half {ι G : Type*} [Fintype ι] [Nonempty ι] [InvolutiveNeg G]
    (χ : ι → G) (hχ : ∀ i, χ i ≠ -χ i) :
    ∃ i, 2 * (Finset.univ.filter (fun j ↦ χ j = -χ i)).card ≤ Fintype.card ι := by
  let s (i : ι) := Finset.univ.filter (fun j ↦ χ j = -χ i)
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun j ↦ (s j).card) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  change 2 * (s i).card ≤ _
  by_cases hp : (s i).Nonempty
  · obtain ⟨j, hj⟩ := hp
    have hji : χ j = -χ i := (Finset.mem_filter.mp hj).2
    have hd : Disjoint (s i) (s j) := by
      rw [Finset.disjoint_left]
      intro k hki hkj
      have hi := (Finset.mem_filter.mp hki).2
      have hj := (Finset.mem_filter.mp hkj).2
      exact hχ i (by simpa [hji] using hj.symm.trans hi)
    have hle : (s i).card ≤ (s j).card := hmin j (Finset.mem_univ j)
    have hu := Finset.card_le_univ (s i ∪ s j)
    rw [Finset.card_union_of_disjoint hd] at hu
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hp, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _

theorem zmod_ne_neg_of_odd {n : ℕ} (hn : Odd n) {r : ZMod n} (hr : r ≠ 0) : r ≠ -r := by
  have hunit : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).2 hn.coprime_two_right.symm
  intro he
  apply hr (hunit.mul_right_injective ?_)
  change (2 : ZMod n) * r = 2 * 0
  rw [mul_zero, two_mul]
  nth_rw 1 [he]
  exact neg_add_cancel r

end Antipodal

section FullCoefficients

open scoped BigOperators Classical

theorem sparseSum_reindex {n m : ℕ} [NeZero n] (χ : Fin m → ZMod n) (τ : Equiv.Perm (Fin m)) :
    sparseSum (χ ∘ τ) = sparseSum χ := by
  unfold sparseSum
  refine Fintype.sum_equiv (τ.embeddingCongr (Equiv.refl _)) _ _ fun x ↦ congrArg ZMod.stdAddChar ?_
  change (∑ i, χ (τ i) * x i) = ∑ i, χ i * x (τ.symm i)
  exact Fintype.sum_equiv τ _ _ fun i ↦ by rw [τ.symm_apply_apply]

end FullCoefficients

end CyclicCompleteMapping

-- Fourier identity and the large and medium entropy estimates from the Round 0 Neon pool.
namespace EMM

open scoped BigOperators Classical
open Finset

section Mod0

noncomputable def ψ (n : ℕ) (a : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ))

lemma ψ_eq_exp_nat (n : ℕ) [NeZero n] (k : ℕ) :
    ψ n (k : ZMod n) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold ψ
  rw [ZMod.val_natCast]
  have hdiv : (k : ℂ) = ((k % n : ℕ) : ℂ) + ((k / n : ℕ) : ℂ) * (n : ℂ) := by
    exact_mod_cast (Nat.mod_add_div' k n).symm
  have hexp : 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
      2 * Real.pi * Complex.I * ((k % n : ℕ) : ℂ) / (n : ℂ) +
        ((k / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv]
    field_simp [hn]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma ψ_zero (n : ℕ) : ψ n 0 = 1 := by
  simp [ψ]

lemma ψ_add (n : ℕ) [NeZero n] (a b : ZMod n) : ψ n (a + b) = ψ n a * ψ n b := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 : ψ n (a + b) = ψ n (((a.val + b.val : ℕ) : ZMod n)) := by
    congr 1; simp
  rw [h1, ψ_eq_exp_nat]
  unfold ψ
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hn]

lemma ψ_sum {ι : Type*} (n : ℕ) [NeZero n] (s : Finset ι) (f : ι → ZMod n) :
    ψ n (∑ i ∈ s, f i) = ∏ i ∈ s, ψ n (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ψ_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ψ_add, ih]

lemma ψ_conj (n : ℕ) [NeZero n] (a : ZMod n) : star (ψ n a) = ψ n (-a) := by
  have hmul : ψ n a * ψ n (-a) = 1 := by rw [← ψ_add, add_neg_cancel, ψ_zero]
  have hnorm : Complex.normSq (ψ n a) = 1 := by
    unfold ψ
    have : 2 * Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ) =
        ((2 * Real.pi * (a.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hcs : ψ n a * star (ψ n a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hnorm]; simp
  have hne : ψ n a ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hcs.trans hmul.symm)

lemma ψ_neg (n : ℕ) [NeZero n] (a : ZMod n) : ψ n (-a) = (ψ n a)⁻¹ := by
  have hmul : ψ n a * ψ n (-a) = 1 := by rw [← ψ_add, add_neg_cancel, ψ_zero]
  exact eq_inv_of_mul_eq_one_right hmul

lemma norm_ψ (n : ℕ) (a : ZMod n) : ‖ψ n a‖ = 1 := by
  unfold ψ
  have : 2 * Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma ψ_ne_one_of_ne_zero (n : ℕ) [NeZero n] {a : ZMod n} (ha : a ≠ 0) : ψ n a ≠ 1 := by
  intro h
  unfold ψ at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h2 : ((a.val : ℝ) / (n : ℝ) : ℂ) = (k : ℂ) := by
    have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ hpiI
    calc 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℝ) / (n : ℝ) : ℂ)
        = 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (n : ℂ) := by push_cast; ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
      _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
  have hreal : (a.val : ℝ) / (n : ℝ) = (k : ℝ) := by
    have := congr_arg Complex.re h2
    simpa using this
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun hv => ha ((ZMod.val_eq_zero a).mp hv))
  have hlt : a.val < n := ZMod.val_lt a
  have h01 : (0 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := by
    rw [← hreal]
    exact ⟨div_pos (Nat.cast_pos.mpr hpos) hn_pos,
      (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hlt)⟩
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h01.1
  have hk1 : k < (1 : ℤ) := by exact_mod_cast h01.2
  omega

lemma sum_ψ_mul (n : ℕ) [NeZero n] (a : ZMod n) :
    ∑ x : ZMod n, ψ n (a * x) = if a = 0 then (n : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [ψ_zero, ZMod.card]
  · set S := ∑ x : ZMod n, ψ n (a * x)
    have hshift : S = ψ n a * S := by
      have h1 : S = ∑ x : ZMod n, ψ n (a * (x + 1)) := by
        symm
        exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun x => ψ n (a * x))
      calc S = ∑ x : ZMod n, ψ n (a * (x + 1)) := h1
        _ = ∑ x : ZMod n, ψ n a * ψ n (a * x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_add, mul_one, ψ_add, mul_comm]
        _ = ψ n a * S := (Finset.mul_sum _ _ _).symm
    have h0 : (1 - ψ n a) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (ψ_ne_one_of_ne_zero n ha).symm)

lemma sum_ψ_inner_prod (n : ℕ) [NeZero n] (f : ZMod n → ZMod n) :
    ∑ χ : ZMod n → ZMod n, ψ n (∑ x : ZMod n, χ x * f x) =
      if f = 0 then (n : ℂ) ^ n else 0 := by
  have hprod : ∑ χ : ZMod n → ZMod n, ψ n (∑ x : ZMod n, χ x * f x) =
      ∏ x : ZMod n, ∑ c : ZMod n, ψ n (c * f x) := by
    simp_rw [ψ_sum]
    exact (Fintype.prod_sum (fun x c => ψ n (c * f x))).symm
  rw [hprod]
  have hterm : ∀ x : ZMod n, ∑ c : ZMod n, ψ n (c * f x) = if f x = 0 then (n : ℂ) else 0 := by
    intro x
    simpa [mul_comm] using sum_ψ_mul n (f x)
  simp_rw [hterm]
  split_ifs with hf
  · simp [hf, ZMod.card]
  · have ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra h; push Not at h; exact hf (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)

lemma sum_univ_zmod_eq_zero_of_odd {n : ℕ} [NeZero n] (hn : Odd n) :
    ∑ x : ZMod n, x = 0 := by
  set S : ZMod n := ∑ x : ZMod n, x
  have hneg : ∑ x : ZMod n, (-x) = S :=
    Equiv.sum_comp (Equiv.neg (ZMod n)) (fun x => x)
  have h2S : (2 : ZMod n) * S = 0 := by
    calc (2 : ZMod n) * S = S + S := two_mul S
      _ = (∑ x : ZMod n, x) + ∑ x : ZMod n, (-x) := by rw [hneg]
      _ = ∑ x : ZMod n, (x + -x) := (Finset.sum_add_distrib).symm
      _ = 0 := by simp
  obtain ⟨k, hk⟩ := hn
  have hunit : ((k + 1 : ℕ) : ZMod n) * (2 : ZMod n) = 1 := by
    have : (k + 1) * 2 = n + 1 := by omega
    calc ((k + 1 : ℕ) : ZMod n) * (2 : ZMod n) = (((k + 1) * 2 : ℕ) : ZMod n) := by push_cast; rfl
      _ = ((n + 1 : ℕ) : ZMod n) := by rw [this]
      _ = 1 := by simp
  calc S = 1 * S := (one_mul S).symm
    _ = ((k + 1 : ℕ) : ZMod n) * (2 : ZMod n) * S := by rw [hunit]
    _ = ((k + 1 : ℕ) : ZMod n) * ((2 : ZMod n) * S) := mul_assoc _ _ _
    _ = 0 := by rw [h2S, mul_zero]

noncomputable def F (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ p : Equiv.Perm (ZMod n), ψ n (- ∑ x : ZMod n, χ x * p x)

noncomputable def F_re (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) : ℝ :=
  (F n χ).re

lemma F_conj_eq (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) : star (F n χ) = F n χ := by
  unfold F
  simp only [star_mul', star_inv₀, Complex.star_def, map_natCast, map_sum]
  congr 1
  have hterm : ∀ p : Equiv.Perm (ZMod n),
      (starRingEnd ℂ) (ψ n (- ∑ x : ZMod n, χ x * p x)) =
        ψ n (- ∑ x : ZMod n, χ x * ((Equiv.neg (ZMod n)) * p) x) := by
    intro p
    change star (ψ n (- ∑ x : ZMod n, χ x * p x)) = _
    rw [ψ_conj, neg_neg]
    congr 1
    simp [Equiv.Perm.mul_apply, Finset.sum_neg_distrib]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft (Equiv.neg (ZMod n)))
    (fun p : Equiv.Perm (ZMod n) => ψ n (- ∑ x : ZMod n, χ x * p x))

lemma ofReal_F_re (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) : (F_re n χ : ℂ) = F n χ := by
  unfold F_re
  have h : (starRingEnd ℂ) (F n χ) = F n χ := F_conj_eq n χ
  exact Complex.conj_eq_iff_re.mp h

lemma abs_F_re (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) : |F_re n χ| = ‖F n χ‖ := by
  rw [← ofReal_F_re n χ, Complex.norm_real, Real.norm_eq_abs]

lemma F_perm_inv (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) (σ : Equiv.Perm (ZMod n)) :
    F n (χ ∘ σ) = F n χ := by
  unfold F
  congr 1
  have hterm : ∀ p : Equiv.Perm (ZMod n),
      ψ n (- ∑ x : ZMod n, (χ ∘ σ) x * p x) =
        ψ n (- ∑ y : ZMod n, χ y * (p * σ⁻¹) y) := by
    intro p
    congr 2
    symm
    refine (Equiv.sum_comp σ (fun y => χ y * (p * σ⁻¹) y)).symm.trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Equiv.Perm.mul_apply]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulRight σ⁻¹)
    (fun p : Equiv.Perm (ZMod n) => ψ n (- ∑ x : ZMod n, χ x * p x))

lemma F_shift_inv {n : ℕ} [NeZero n] (hn : Odd n) (χ : ZMod n → ZMod n) (t : ZMod n) :
    F n (fun x => χ x + t) = F n χ := by
  unfold F
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  have hsump : ∑ x : ZMod n, p x = 0 := by
    rw [Equiv.sum_comp p (fun y => y)]
    exact sum_univ_zmod_eq_zero_of_odd hn
  calc ∑ x : ZMod n, (χ x + t) * p x
      = ∑ x : ZMod n, (χ x * p x + t * p x) := by simp [add_mul]
    _ = (∑ x : ZMod n, χ x * p x) + t * ∑ x : ZMod n, p x := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ x : ZMod n, χ x * p x := by rw [hsump, mul_zero, add_zero]

lemma F_zero (n : ℕ) [NeZero n] : F n 0 = 1 := by
  unfold F
  have hcard : Fintype.card (Equiv.Perm (ZMod n)) = n.factorial := by
    rw [Fintype.card_perm, ZMod.card]
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [ψ_zero, hcard, hne]

lemma norm_F_le_one (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) : ‖F n χ‖ ≤ 1 := by
  unfold F
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hcard : Fintype.card (Equiv.Perm (ZMod n)) = n.factorial := by
    rw [Fintype.card_perm, ZMod.card]
  have hsum : ‖∑ p : Equiv.Perm (ZMod n), ψ n (- ∑ x : ZMod n, χ x * p x)‖ ≤ (n.factorial : ℝ) := by
    calc ‖∑ p : Equiv.Perm (ZMod n), ψ n (- ∑ x : ZMod n, χ x * p x)‖
        ≤ ∑ p : Equiv.Perm (ZMod n), ‖ψ n (- ∑ x : ZMod n, χ x * p x)‖ := norm_sum_le _ _
      _ = ∑ _p : Equiv.Perm (ZMod n), (1 : ℝ) := by simp [norm_ψ]
      _ = (n.factorial : ℝ) := by simp [hcard]
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [inv_mul_le_iff₀ hf, mul_one]
  exact hsum

lemma sum_F_sq_parseval (n : ℕ) [NeZero n] :
    ∑ χ : ZMod n → ZMod n, ‖F n χ‖ ^ 2 = (n : ℝ) ^ n / (n.factorial : ℝ) := by
  have hC : ∑ χ : ZMod n → ZMod n, F n χ * star (F n χ) = ((n : ℂ) ^ n / (n.factorial : ℂ)) := by
    have hmul : ∀ χ : ZMod n → ZMod n, F n χ * star (F n χ) =
        (n.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ *
          ∑ p₁ : Equiv.Perm (ZMod n), ∑ p₂ : Equiv.Perm (ZMod n),
            ψ n (∑ x : ZMod n, χ x * (p₂ x - p₁ x)) := by
      intro χ
      unfold F
      simp only [star_mul', star_inv₀, Complex.star_def, map_natCast, map_sum]
      have h1 : ∀ p : Equiv.Perm (ZMod n),
          (starRingEnd ℂ) (ψ n (- ∑ x : ZMod n, χ x * p x)) = ψ n (∑ x : ZMod n, χ x * p x) := by
        intro p
        change star (ψ n (- ∑ x : ZMod n, χ x * p x)) = _
        rw [ψ_conj, neg_neg]
      simp_rw [h1]
      have hrearr :
          ((n.factorial : ℂ)⁻¹ * ∑ p₁ : Equiv.Perm (ZMod n), ψ n (- ∑ x, χ x * p₁ x)) *
          ((n.factorial : ℂ)⁻¹ * ∑ p₂ : Equiv.Perm (ZMod n), ψ n (∑ x, χ x * p₂ x)) =
          (n.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ *
            ((∑ p₁ : Equiv.Perm (ZMod n), ψ n (- ∑ x, χ x * p₁ x)) *
              (∑ p₂ : Equiv.Perm (ZMod n), ψ n (∑ x, χ x * p₂ x))) := by ring
      rw [hrearr]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
      rw [← ψ_add]
      congr 1
      rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hmul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ p₁ : Equiv.Perm (ZMod n),
        ∑ χ : ZMod n → ZMod n, ∑ p₂ : Equiv.Perm (ZMod n),
          ψ n (∑ x : ZMod n, χ x * (p₂ x - p₁ x)) =
        ∑ p₂ : Equiv.Perm (ZMod n), ∑ χ : ZMod n → ZMod n,
          ψ n (∑ x : ZMod n, χ x * (p₂ x - p₁ x)) := fun _ => Finset.sum_comm
    simp_rw [hswap]
    have hinner : ∀ p₁ p₂ : Equiv.Perm (ZMod n),
        ∑ χ : ZMod n → ZMod n, ψ n (∑ x : ZMod n, χ x * (p₂ x - p₁ x)) =
          if p₂ = p₁ then (n : ℂ) ^ n else 0 := by
      intro p₁ p₂
      have h := sum_ψ_inner_prod n (fun x => p₂ x - p₁ x)
      rw [h]
      congr 1
      refine propext ⟨fun h0 => Equiv.ext fun x => sub_eq_zero.mp (congr_fun h0 x),
        fun heq => by subst heq; ext x; simp⟩
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, ZMod.card, nsmul_eq_mul]
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hf]
  have hre := congr_arg Complex.re hC
  have hlhs : (∑ χ : ZMod n → ZMod n, F n χ * star (F n χ)).re =
      ∑ χ : ZMod n → ZMod n, ‖F n χ‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hrhs : ((n : ℂ) ^ n / (n.factorial : ℂ)).re = (n : ℝ) ^ n / (n.factorial : ℝ) := by
    have : ((n : ℂ) ^ n / (n.factorial : ℂ)) = (((n : ℝ) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  exact hre

lemma fourier_count_identity (n : ℕ) [NeZero n] :
    (Nat.card {σ : Equiv.Perm (ZMod n) // Function.Bijective fun x ↦ x + σ x} : ℝ) /
      ((n.factorial : ℝ) ^ 2 / (n : ℝ) ^ (n - 1)) =
    (n : ℝ)⁻¹ * ∑ χ : ZMod n → ZMod n, (F_re n χ) ^ 3 := by
  set z := Nat.card {σ : Equiv.Perm (ZMod n) // Function.Bijective fun x ↦ x + σ x}
  set T := {p : Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n) //
    ∀ x, p.1 x + p.2.1 x = p.2.2 x}
  have hTcard : Nat.card T = n.factorial * z := by
    let e : T ≃ Equiv.Perm (ZMod n) ×
        {σ : Equiv.Perm (ZMod n) // Function.Bijective fun x ↦ x + σ x} :=
      { toFun := fun ⟨⟨p₁, p₂, p₃⟩, h⟩ =>
          ⟨p₁, ⟨p₂ * p₁⁻¹, by
            have hfun : (fun x => x + (p₂ * p₁⁻¹) x) = (p₃ * p₁⁻¹ : Equiv.Perm (ZMod n)) := by
              ext x
              have hx := h (p₁⁻¹ x)
              simpa [Equiv.Perm.mul_apply] using hx
            rw [hfun]
            exact (p₃ * p₁⁻¹).bijective⟩⟩
        invFun := fun ⟨p₁, ⟨σ, hσ⟩⟩ =>
          ⟨⟨p₁, σ * p₁, (Equiv.ofBijective _ hσ) * p₁⟩, fun x => by
            simp [Equiv.Perm.mul_apply]⟩
        left_inv := by
          rintro ⟨⟨p₁, p₂, p₃⟩, h⟩
          apply Subtype.ext
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · ext x; simp
          · ext x; simp [h]
        right_inv := by
          rintro ⟨p₁, ⟨σ, hσ⟩⟩
          refine Prod.ext rfl (Subtype.ext ?_)
          ext x; simp }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm, ZMod.card]
  have hC : ∑ χ : ZMod n → ZMod n, (F n χ) ^ 3 =
      ((n : ℂ) ^ n / (n.factorial : ℂ) ^ 3) * (Nat.card T : ℂ) := by
    have hcube : ∀ χ : ZMod n → ZMod n, (F n χ) ^ 3 =
        (n.factorial : ℂ)⁻¹ ^ 3 *
          ∑ p₁ : Equiv.Perm (ZMod n), ∑ p₂ : Equiv.Perm (ZMod n), ∑ p₃ : Equiv.Perm (ZMod n),
            ψ n (∑ x : ZMod n, χ x * (p₁ x + p₂ x - p₃ x)) := by
      intro χ
      have hc : (F n χ) ^ 3 = star (F n χ) * star (F n χ) * F n χ := by
        rw [F_conj_eq]; ring
      rw [hc]
      unfold F
      simp only [star_mul', star_inv₀, Complex.star_def, map_natCast, map_sum]
      have h1 : ∀ p : Equiv.Perm (ZMod n),
          (starRingEnd ℂ) (ψ n (- ∑ x : ZMod n, χ x * p x)) = ψ n (∑ x : ZMod n, χ x * p x) := by
        intro p
        change star (ψ n (- ∑ x : ZMod n, χ x * p x)) = _
        rw [ψ_conj, neg_neg]
      simp_rw [h1]
      have hl : ((n.factorial : ℂ)⁻¹ * ∑ p₁ : Equiv.Perm (ZMod n), ψ n (∑ x, χ x * p₁ x)) *
          ((n.factorial : ℂ)⁻¹ * ∑ p₂ : Equiv.Perm (ZMod n), ψ n (∑ x, χ x * p₂ x)) *
          ((n.factorial : ℂ)⁻¹ * ∑ p₃ : Equiv.Perm (ZMod n), ψ n (- ∑ x, χ x * p₃ x)) =
          (n.factorial : ℂ)⁻¹ ^ 3 *
            ((∑ p₁ : Equiv.Perm (ZMod n), ψ n (∑ x, χ x * p₁ x)) *
              (∑ p₂ : Equiv.Perm (ZMod n), ψ n (∑ x, χ x * p₂ x)) *
              (∑ p₃ : Equiv.Perm (ZMod n), ψ n (- ∑ x, χ x * p₃ x))) := by ring
      rw [hl]
      congr 1
      rw [mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₃ _ => ?_
      rw [← ψ_add, ← ψ_add]
      congr 1
      rw [← Finset.sum_add_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hcube, ← Finset.mul_sum]
    have hcomm : ∑ χ : ZMod n → ZMod n,
        ∑ p₁ : Equiv.Perm (ZMod n), ∑ p₂ : Equiv.Perm (ZMod n), ∑ p₃ : Equiv.Perm (ZMod n),
          ψ n (∑ x : ZMod n, χ x * (p₁ x + p₂ x - p₃ x)) =
        ∑ p₁ : Equiv.Perm (ZMod n), ∑ p₂ : Equiv.Perm (ZMod n), ∑ p₃ : Equiv.Perm (ZMod n),
          ∑ χ : ZMod n → ZMod n, ψ n (∑ x : ZMod n, χ x * (p₁ x + p₂ x - p₃ x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_comm
    rw [hcomm]
    have hinner : ∀ p₁ p₂ p₃ : Equiv.Perm (ZMod n),
        ∑ χ : ZMod n → ZMod n, ψ n (∑ x : ZMod n, χ x * (p₁ x + p₂ x - p₃ x)) =
          if ∀ x, p₁ x + p₂ x = p₃ x then (n : ℂ) ^ n else 0 := by
      intro p₁ p₂ p₃
      rw [sum_ψ_inner_prod]
      congr 1
      exact propext ⟨fun h x => sub_eq_zero.mp (congr_fun h x),
        fun h => funext fun x => sub_eq_zero.mpr (h x)⟩
    simp_rw [hinner]
    have hcount : ∑ p₁ : Equiv.Perm (ZMod n), ∑ p₂ : Equiv.Perm (ZMod n),
        ∑ p₃ : Equiv.Perm (ZMod n), (if ∀ x, p₁ x + p₂ x = p₃ x then (n : ℂ) ^ n else 0) =
        (Nat.card T : ℂ) * (n : ℂ) ^ n := by
      rw [← Finset.sum_product', ← Finset.sum_product']
      have hcardT : Nat.card T = (Finset.univ.filter
          (fun p : Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n) =>
            ∀ x, p.1 x + p.2.1 x = p.2.2 x)).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hcardT]
      have hflat : ∑ p : (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n)) × Equiv.Perm (ZMod n),
          (if ∀ x, p.1.1 x + p.1.2 x = p.2 x then (n : ℂ) ^ n else 0) =
          ∑ p : Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n),
            (if ∀ x, p.1 x + p.2.1 x = p.2.2 x then (n : ℂ) ^ n else 0) :=
        Equiv.sum_comp (Equiv.prodAssoc _ _ _)
          (fun p : Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n) =>
            if ∀ x, p.1 x + p.2.1 x = p.2.2 x then (n : ℂ) ^ n else 0)
      rw [show Finset.univ ×ˢ Finset.univ = (Finset.univ : Finset (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))) from Finset.univ_product_univ]
      rw [show Finset.univ ×ˢ Finset.univ = (Finset.univ : Finset ((Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n)) × Equiv.Perm (ZMod n))) from Finset.univ_product_univ]
      rw [hflat]
      simp [Finset.sum_ite]
    rw [hcount]
    ring
  have hre := congr_arg Complex.re hC
  have hlhs : (∑ χ : ZMod n → ZMod n, (F n χ) ^ 3).re = ∑ χ : ZMod n → ZMod n, (F_re n χ) ^ 3 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← ofReal_F_re n χ]
    norm_cast
  have hrhs : (((n : ℂ) ^ n / (n.factorial : ℂ) ^ 3) * (Nat.card T : ℂ)).re =
      ((n : ℝ) ^ n / (n.factorial : ℝ) ^ 3) * (Nat.card T : ℝ) := by
    have : ((n : ℂ) ^ n / (n.factorial : ℂ) ^ 3) * (Nat.card T : ℂ) =
        ((((n : ℝ) ^ n / (n.factorial : ℝ) ^ 3) * (Nat.card T : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hlhs, hrhs, hTcard, Nat.cast_mul] at hre
  have hn_pos : 0 < n := NeZero.pos n
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hfr : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : (n : ℝ) ^ n = (n : ℝ) * (n : ℝ) ^ (n - 1) := by
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
    calc (n : ℝ) ^ n = (n : ℝ) ^ (n - 1 + 1) := by rw [h1]
      _ = (n : ℝ) * (n : ℝ) ^ (n - 1) := by rw [pow_succ, mul_comm]
  rw [hre, hpow]
  field_simp [hnr, hfr]

end Mod0

section Mod1

noncomputable def freq {n : ℕ} [NeZero n] (χ : ZMod n → ZMod n) (r : ZMod n) : ℕ :=
  (Finset.univ.filter (fun x => χ x = r)).card

noncomputable def orbitCard (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) : ℕ :=
  (Finset.univ.image (fun σ : Equiv.Perm (ZMod n) => χ ∘ σ)).card

lemma sum_freq (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) :
    ∑ r : ZMod n, freq χ r = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := χ) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa [freq, ZMod.card] using h.symm

lemma orbitCard_mul_prod_freq_factorial (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) :
    orbitCard n χ * ∏ r : ZMod n, (freq χ r).factorial = n.factorial := by
  let O := Finset.univ.image (fun σ : Equiv.Perm (ZMod n) => χ ∘ σ)
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (ZMod n))).card = n.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, ZMod.card]
  rw [← hcard_perm]
  have hfib : ∀ ψ ∈ O, (Finset.univ.filter (fun σ : Equiv.Perm (ZMod n) => χ ∘ σ = ψ)).card =
      ∏ r : ZMod n, (freq χ r).factorial := by
    intro ψ hψ
    obtain ⟨σ₀, _, rfl⟩ := Finset.mem_image.mp hψ
    have hbij : (Finset.univ.filter (fun σ : Equiv.Perm (ZMod n) => χ ∘ σ = χ ∘ σ₀)).card =
        (Finset.univ.filter (fun τ : Equiv.Perm (ZMod n) => χ ∘ τ = χ)).card := by
      refine Finset.card_bij (fun σ _ => σ * σ₀⁻¹) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        ext x
        have := congr_fun hσ (σ₀⁻¹ x)
        simpa [Function.comp_def, Equiv.Perm.mul_apply] using this
      · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
      · intro τ hτ
        refine ⟨τ * σ₀, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        ext x
        have := congr_fun hτ (σ₀ x)
        simpa [Function.comp_def, Equiv.Perm.mul_apply] using this
    rw [hbij]
    let S := {τ : Equiv.Perm (ZMod n) // χ ∘ τ = χ}
    let P := ∀ r : ZMod n, Equiv.Perm {x : ZMod n // χ x = r}
    have hinv_eq : ∀ (f : P) (r₁ r₂ : ZMod n) (hr : r₁ = r₂) (y : ZMod n)
        (hy₁ : χ y = r₁) (hy₂ : χ y = r₂),
        ((f r₁)⁻¹ ⟨y, hy₁⟩).1 = ((f r₂)⁻¹ ⟨y, hy₂⟩).1 := by
      intro f r₁ r₂ hr y hy₁ hy₂; subst hr; rfl
    have hfwd_eq : ∀ (f : P) (r₁ r₂ : ZMod n) (hr : r₁ = r₂) (y : ZMod n)
        (hy₁ : χ y = r₁) (hy₂ : χ y = r₂),
        ((f r₁) ⟨y, hy₁⟩).1 = ((f r₂) ⟨y, hy₂⟩).1 := by
      intro f r₁ r₂ hr y hy₁ hy₂; subst hr; rfl
    let e : S ≃ P :=
      { toFun := fun ⟨τ, hτ⟩ r =>
          { toFun := fun ⟨x, hx⟩ => ⟨τ x, by simpa [Function.comp_def, hx] using congr_fun hτ x⟩
            invFun := fun ⟨x, hx⟩ => ⟨τ⁻¹ x, by
              have := congr_fun hτ (τ⁻¹ x)
              simpa [Function.comp_def, hx] using this.symm⟩
            left_inv := fun ⟨x, _⟩ => by ext; simp
            right_inv := fun ⟨x, _⟩ => by ext; simp }
        invFun := fun f =>
          ⟨{ toFun := fun x => (f (χ x) ⟨x, rfl⟩).1
             invFun := fun x => ((f (χ x))⁻¹ ⟨x, rfl⟩).1
             left_inv := fun x => by
               dsimp only
               set y := (f (χ x) ⟨x, rfl⟩).1
               have hy : χ y = χ x := (f (χ x) ⟨x, rfl⟩).2
               rw [hinv_eq f (χ y) (χ x) hy y rfl hy]
               exact congr_arg Subtype.val ((f (χ x)).symm_apply_apply ⟨x, rfl⟩)
             right_inv := fun x => by
               dsimp only
               set y := ((f (χ x))⁻¹ ⟨x, rfl⟩).1
               have hy : χ y = χ x := ((f (χ x))⁻¹ ⟨x, rfl⟩).2
               rw [hfwd_eq f (χ y) (χ x) hy y rfl hy]
               exact congr_arg Subtype.val ((f (χ x)).apply_symm_apply ⟨x, rfl⟩) }, by
            ext x
            exact (f (χ x) ⟨x, rfl⟩).2⟩
        left_inv := fun ⟨τ, hτ⟩ => by
          apply Subtype.ext; ext x; rfl
        right_inv := fun f => by
          funext r; ext ⟨x, hx⟩; subst hx; rfl }
    have hScard : (Finset.univ.filter (fun τ : Equiv.Perm (ZMod n) => χ ∘ τ = χ)).card =
        Fintype.card S := (Fintype.card_subtype _).symm
    rw [hScard, Fintype.card_congr e, Fintype.card_pi]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fintype.card_perm, Fintype.card_subtype]
    simp only [freq]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (ZMod n) => χ ∘ σ)
    (s := Finset.univ) (t := O) (fun σ _ => Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  rfl

lemma orbitCard_pos (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) : 0 < orbitCard n χ := by
  unfold orbitCard
  exact Finset.card_pos.mpr ⟨χ ∘ (1 : Equiv.Perm (ZMod n)),
    Finset.mem_image_of_mem _ (Finset.mem_univ (1 : Equiv.Perm (ZMod n)))⟩

lemma orbitCard_mul_F_sq_le (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) :
    (orbitCard n χ : ℝ) * ‖F n χ‖ ^ 2 ≤ (n : ℝ) ^ n / (n.factorial : ℝ) := by
  let O := Finset.univ.image (fun σ : Equiv.Perm (ZMod n) => χ ∘ σ)
  have hconst : ∑ ψ ∈ O, ‖F n ψ‖ ^ 2 = (orbitCard n χ : ℝ) * ‖F n χ‖ ^ 2 := by
    have : ∀ ψ ∈ O, ‖F n ψ‖ ^ 2 = ‖F n χ‖ ^ 2 := by
      intro ψ hψ
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hψ
      rw [F_perm_inv]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [← hconst, ← sum_F_sq_parseval n]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

lemma pow_div_factorial_le_exp (n : ℕ) : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n := by
  have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  exact (Finset.single_le_sum (fun k _ => by positivity) hmem).trans h

lemma high_entropy_sum_le (n : ℕ) [NeZero n] :
    ∑ χ ∈ Finset.univ.filter (fun χ : ZMod n → ZMod n => Real.exp (10 * n) ≤ (orbitCard n χ : ℝ)),
      ‖F n χ‖ ^ 3 ≤ Real.exp (-(7 / 2 : ℝ) * n) := by
  have hpt : ∀ χ ∈ Finset.univ.filter
      (fun χ : ZMod n → ZMod n => Real.exp (10 * n) ≤ (orbitCard n χ : ℝ)),
      ‖F n χ‖ ≤ Real.exp (-(9 / 2 : ℝ) * n) := by
    intro χ hχ
    have horb : Real.exp (10 * n) ≤ (orbitCard n χ : ℝ) := (Finset.mem_filter.mp hχ).2
    have hsq : ‖F n χ‖ ^ 2 ≤ Real.exp (-(9 : ℝ) * n) := by
      have h1 := orbitCard_mul_F_sq_le n χ
      have h2 := pow_div_factorial_le_exp n
      have h3 : Real.exp (10 * n) * ‖F n χ‖ ^ 2 ≤ Real.exp n :=
        (mul_le_mul_of_nonneg_right horb (sq_nonneg _)).trans (h1.trans h2)
      calc ‖F n χ‖ ^ 2 ≤ Real.exp n / Real.exp (10 * n) :=
            (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)
        _ = Real.exp ((n : ℝ) - 10 * n) := (Real.exp_sub _ _).symm
        _ = Real.exp (-(9 : ℝ) * n) := by congr 1; ring
    have hsq' : ‖F n χ‖ ^ 2 ≤ (Real.exp (-(9 / 2 : ℝ) * n)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      convert hsq using 2
      ring
    nlinarith [norm_nonneg (F n χ), Real.exp_pos (-(9 / 2 : ℝ) * n)]
  calc ∑ χ ∈ Finset.univ.filter (fun χ : ZMod n → ZMod n => Real.exp (10 * n) ≤ (orbitCard n χ : ℝ)),
        ‖F n χ‖ ^ 3
      = ∑ χ ∈ Finset.univ.filter (fun χ : ZMod n → ZMod n => Real.exp (10 * n) ≤ (orbitCard n χ : ℝ)),
        ‖F n χ‖ * ‖F n χ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun χ _ => by ring
    _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : ZMod n → ZMod n => Real.exp (10 * n) ≤ (orbitCard n χ : ℝ)),
        Real.exp (-(9 / 2 : ℝ) * n) * ‖F n χ‖ ^ 2 := by
        refine Finset.sum_le_sum fun χ hχ => mul_le_mul_of_nonneg_right (hpt χ hχ) (sq_nonneg _)
    _ = Real.exp (-(9 / 2 : ℝ) * n) *
        ∑ χ ∈ Finset.univ.filter (fun χ : ZMod n → ZMod n => Real.exp (10 * n) ≤ (orbitCard n χ : ℝ)),
          ‖F n χ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-(9 / 2 : ℝ) * n) * ∑ χ : ZMod n → ZMod n, ‖F n χ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    _ = Real.exp (-(9 / 2 : ℝ) * n) * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
        rw [sum_F_sq_parseval]
    _ ≤ Real.exp (-(9 / 2 : ℝ) * n) * Real.exp n :=
        mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp n) (Real.exp_pos _).le
    _ = Real.exp (-(7 / 2 : ℝ) * n) := by
        rw [← Real.exp_add]; congr 1; ring

end Mod1

section Mod2

lemma ψ_pow (n : ℕ) [NeZero n] (a : ZMod n) (k : ℕ) : ψ n a ^ k = ψ n ((k : ZMod n) * a) := by
  induction k with
  | zero => simp [ψ_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← ψ_add]
    congr 1
    push_cast
    ring

lemma geom_mean_le_arith_mean_pow {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) :
    ∏ i : ι, g i ≤ ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, g i) ^ Fintype.card ι := by
  set k := Fintype.card ι
  have hk_pos : 0 < k := Fintype.card_pos
  have hkr_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ (k : ℝ)⁻¹ := fun _ _ => by positivity
  have hw_sum : ∑ _i : ι, (k : ℝ)⁻¹ = 1 := by
    simp [k, hkr_pos.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (k : ℝ)⁻¹) g
    hw_nonneg hw_sum (fun i _ => hg i)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hg i) _) hgm k
  rw [← Finset.prod_pow] at hpow
  have hlhs : ∏ i : ι, (g i ^ (k : ℝ)⁻¹) ^ k = ∏ i : ι, g i := by
    refine Finset.prod_congr rfl fun i _ => Real.rpow_inv_natCast_pow (hg i) hk_pos.ne'
  rw [hlhs, ← Finset.mul_sum] at hpow
  exact hpow

lemma factorial_le_e_mul_self_mul_pow (a : ℕ) (ha : 1 ≤ a) :
    (a.factorial : ℝ) ≤ Real.exp 1 * (a : ℝ) * ((a : ℝ) / Real.exp 1) ^ a := by
  induction a with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, pow_one]
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [he]
      rfl
    | succ k =>
      set m := k + 1
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
      have hih := ih hm1
      have hmr_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hm1r_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hexp_ineq : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ (Real.exp 1)⁻¹ := by
        have hstep : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          have h1 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) = -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 := by
            push_cast; field_simp [hm1r_pos.ne']; ring
          rw [h1]
          exact Real.add_one_le_exp _
        have hpow := pow_le_pow_left₀ (by positivity) hstep (m + 1)
        rw [← Real.exp_nat_mul] at hpow
        have hmul : ((m + 1 : ℕ) : ℝ) * (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) = -1 := by
          field_simp [hm1r_pos.ne']
        rw [hmul, Real.exp_neg] at hpow
        exact hpow
      have hkey : (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m ≤
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
        have h1 : (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m =
            (m : ℝ) ^ (m + 1) / (Real.exp 1) ^ m := by
          rw [div_pow, pow_succ]; ring
        have h2 : (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) =
            ((m + 1 : ℕ) : ℝ) ^ (m + 1) / (Real.exp 1) ^ (m + 1) := div_pow _ _ _
        rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : (m : ℝ) ^ (m + 1) * Real.exp 1 ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
          rw [div_pow] at hexp_ineq
          have := (div_le_iff₀ (by positivity)).mp hexp_ineq
          have h4 := (mul_le_mul_iff_of_pos_right he_pos).mpr this
          have : (Real.exp 1)⁻¹ * ((m + 1 : ℕ) : ℝ) ^ (m + 1) * Real.exp 1 =
              ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by field_simp [he_pos.ne']
          linarith
        calc (m : ℝ) ^ (m + 1) * Real.exp 1 ^ (m + 1)
            = ((m : ℝ) ^ (m + 1) * Real.exp 1) * Real.exp 1 ^ m := by rw [pow_succ]; ring
          _ ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) * Real.exp 1 ^ m :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
      calc (((m + 1).factorial : ℕ) : ℝ)
          = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
        _ ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) := by ring
        _ ≤ Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)

lemma srh_finite_sum_bound (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) :
    ‖F n χ‖ ^ 2 * (orbitCard n χ : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / ((Finset.univ.image χ).card : ℝ)) ^ (Finset.univ.image χ).card := by
  set R : Finset (ZMod n) := Finset.univ.image χ
  set k : ℕ := R.card
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨χ 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have : Nonempty R := Finset.Nonempty.coe_sort (Finset.card_pos.mp hk_pos)
  have hfreq_pos : ∀ r : R, 0 < freq χ r.1 := by
    intro ⟨r, hr⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
  have hfreq_zero : ∀ r : ZMod n, r ∉ R → freq χ r = 0 := by
    intro r hr
    rw [freq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hr (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
  have hsum_R : ∑ r : R, freq χ r.1 = n := by
    calc ∑ r : R, freq χ r.1
        = ∑ r ∈ R, freq χ r := Finset.sum_coe_sort R (fun r => freq χ r)
      _ = ∑ r ∈ Finset.univ, freq χ r :=
          Finset.sum_subset (Finset.subset_univ R) fun r _ hr => hfreq_zero r hr
      _ = n := sum_freq n χ
  have hprod_fac : ∏ r : R, (freq χ r.1).factorial = ∏ r : ZMod n, (freq χ r).factorial := by
    calc ∏ r : R, (freq χ r.1).factorial
        = ∏ r ∈ R, (freq χ r).factorial := Finset.prod_coe_sort R (fun r => (freq χ r).factorial)
      _ = ∏ r ∈ Finset.univ, (freq χ r).factorial := by
          refine Finset.prod_subset (Finset.subset_univ R) fun r _ hr => by
            rw [hfreq_zero r hr, Nat.factorial_zero]
  set M := n + 1
  have : NeZero M := ⟨Nat.succ_ne_zero n⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let p_val (r : R) : ℝ := (freq χ r.1 : ℝ) / (n : ℝ)
  have hp_pos : ∀ r : R, 0 < p_val r := fun r => div_pos (Nat.cast_pos.mpr (hfreq_pos r)) hn_pos
  let z (θ : R → ZMod M) (r : R) : ℂ := ((Real.sqrt (p_val r) : ℝ) : ℂ) * ψ M (θ r)
  let I : ℂ := ((M : ℂ) ^ k)⁻¹ * ∑ θ : R → ZMod M,
    (∏ r : R, z θ r ^ freq χ r.1) *
      ∏ x : ZMod n, ∑ r : R, ψ n (-(r.1 * x)) * star (z θ r)
  -- Step A: Evaluate I via expanding prod_sum and orthogonality over ZMod M
  let b (f : ZMod n → R) (r : R) : ℕ := (Finset.univ.filter (fun x => f x = r)).card
  have hI_eval : I = (∏ r : R, (p_val r : ℂ) ^ freq χ r.1) *
      ∑ f ∈ Finset.univ.filter (fun f : ZMod n → R => ∀ r : R, b f r = freq χ r.1),
        ∏ x : ZMod n, ψ n (-((f x).1 * x)) := by
    have hexp : ∀ θ : R → ZMod M,
        ∏ x : ZMod n, ∑ r : R, ψ n (-(r.1 * x)) * star (z θ r) =
          ∑ f : ZMod n → R, (∏ x : ZMod n, ψ n (-((f x).1 * x))) *
            ∏ r : R, star (z θ r) ^ b f r := by
      intro θ
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have hfib := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := f) (fun _ _ => Finset.mem_univ _) (fun x => star (z θ (f x)))
      rw [← hfib]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hconst : ∀ x ∈ Finset.univ.filter (fun x => f x = r),
          star (z θ (f x)) = star (z θ r) := fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    have hI1 : I = ∑ f : ZMod n → R, (∏ x : ZMod n, ψ n (-((f x).1 * x))) *
        (((M : ℂ) ^ k)⁻¹ * ∑ θ : R → ZMod M,
          ∏ r : R, (z θ r ^ freq χ r.1 * star (z θ r) ^ b f r)) := by
      dsimp only [I]
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    rw [hI1]
    have hinner : ∀ f : ZMod n → R,
        ((M : ℂ) ^ k)⁻¹ * ∑ θ : R → ZMod M,
          ∏ r : R, (z θ r ^ freq χ r.1 * star (z θ r) ^ b f r) =
        if ∀ r : R, b f r = freq χ r.1 then ∏ r : R, (p_val r : ℂ) ^ freq χ r.1 else 0 := by
      intro f
      have hcardR : Fintype.card R = k := Fintype.card_coe R
      have hMk : ((M : ℂ) ^ k)⁻¹ = ∏ _r : R, (M : ℂ)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, hcardR, inv_pow]
      have hps : ∑ θ : R → ZMod M, ∏ r : R, (z θ r ^ freq χ r.1 * star (z θ r) ^ b f r) =
          ∏ r : R, ∑ t : ZMod M,
            (((Real.sqrt (p_val r) : ℝ) : ℂ) * ψ M t) ^ freq χ r.1 *
              star (((Real.sqrt (p_val r) : ℝ) : ℂ) * ψ M t) ^ b f r := by
        dsimp only [z]
        exact (Fintype.prod_sum (fun r t =>
          (((Real.sqrt (p_val r) : ℝ) : ℂ) * ψ M t) ^ freq χ r.1 *
            star (((Real.sqrt (p_val r) : ℝ) : ℂ) * ψ M t) ^ b f r)).symm
      rw [hMk, hps, ← Finset.prod_mul_distrib]
      have hfac : ∀ r : R,
          (M : ℂ)⁻¹ * ∑ t : ZMod M,
            (((Real.sqrt (p_val r) : ℝ) : ℂ) * ψ M t) ^ freq χ r.1 *
              star (((Real.sqrt (p_val r) : ℝ) : ℂ) * ψ M t) ^ b f r =
          if b f r = freq χ r.1 then (p_val r : ℂ) ^ freq χ r.1 else 0 := by
        intro r
        have hterm : ∀ t : ZMod M,
            (((Real.sqrt (p_val r) : ℝ) : ℂ) * ψ M t) ^ freq χ r.1 *
              star (((Real.sqrt (p_val r) : ℝ) : ℂ) * ψ M t) ^ b f r =
            ((Real.sqrt (p_val r) : ℝ) : ℂ) ^ (freq χ r.1 + b f r) *
              ψ M (((freq χ r.1 : ZMod M) - (b f r : ZMod M)) * t) := by
          intro t
          rw [mul_pow, star_mul', mul_pow, Complex.star_def, Complex.conj_ofReal, ψ_pow]
          have hst : (starRingEnd ℂ) (ψ M t) ^ b f r = ψ M (-((b f r : ZMod M) * t)) := by
            change star (ψ M t) ^ b f r = _
            rw [ψ_conj, ψ_pow]
            congr 1; ring
          rw [hst]
          have hadd : ψ M ((freq χ r.1 : ZMod M) * t) * ψ M (-((b f r : ZMod M) * t)) =
              ψ M (((freq χ r.1 : ZMod M) - (b f r : ZMod M)) * t) := by
            rw [← ψ_add]; congr 1; ring
          calc ((Real.sqrt (p_val r) : ℝ) : ℂ) ^ freq χ r.1 * ψ M ((freq χ r.1 : ZMod M) * t) *
                (((Real.sqrt (p_val r) : ℝ) : ℂ) ^ b f r * ψ M (-((b f r : ZMod M) * t)))
              = (((Real.sqrt (p_val r) : ℝ) : ℂ) ^ freq χ r.1 * ((Real.sqrt (p_val r) : ℝ) : ℂ) ^ b f r) *
                (ψ M ((freq χ r.1 : ZMod M) * t) * ψ M (-((b f r : ZMod M) * t))) := by ring
            _ = ((Real.sqrt (p_val r) : ℝ) : ℂ) ^ (freq χ r.1 + b f r) *
                ψ M (((freq χ r.1 : ZMod M) - (b f r : ZMod M)) * t) := by rw [pow_add, hadd]
        simp_rw [hterm, ← Finset.mul_sum, sum_ψ_mul]
        have ha_lt : freq χ r.1 < M := by
          have : freq χ r.1 ≤ n := by
            have := Finset.card_le_univ (Finset.univ.filter (fun x : ZMod n => χ x = r.1))
            simpa [freq, ZMod.card] using this
          omega
        have hb_lt : b f r < M := by
          have : b f r ≤ n := by
            have := Finset.card_le_univ (Finset.univ.filter (fun x : ZMod n => f x = r))
            simpa [b, ZMod.card] using this
          omega
        have heq_iff : (freq χ r.1 : ZMod M) - (b f r : ZMod M) = 0 ↔ b f r = freq χ r.1 := by
          rw [sub_eq_zero, eq_comm]
          constructor
          · intro h
            have hv := congr_arg ZMod.val h
            rwa [ZMod.val_natCast_of_lt hb_lt, ZMod.val_natCast_of_lt ha_lt] at hv
          · intro h; rw [h]
        simp only [heq_iff]
        split_ifs with h2
        · have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
          rw [h2]
          have hsq : ((Real.sqrt (p_val r) : ℝ) : ℂ) ^ (freq χ r.1 + freq χ r.1) =
              (p_val r : ℂ) ^ freq χ r.1 := by
            rw [← two_mul, pow_mul]
            congr 1
            norm_cast
            exact Real.sq_sqrt (hp_pos r).le
          rw [hsq]
          field_simp [hM]
        · simp
      have hprod_eq : ∏ r : R, (M : ℂ)⁻¹ * ∑ t : ZMod M,
            (((Real.sqrt (p_val r) : ℝ) : ℂ) * ψ M t) ^ freq χ r.1 *
              star (((Real.sqrt (p_val r) : ℝ) : ℂ) * ψ M t) ^ b f r =
          ∏ r : R, (if b f r = freq χ r.1 then (p_val r : ℂ) ^ freq χ r.1 else 0) :=
        Finset.prod_congr rfl fun r _ => hfac r
      rw [hprod_eq]
      split_ifs with hall
      · exact Finset.prod_congr rfl fun r _ => if_pos (hall r)
      · push Not at hall
        obtain ⟨r₀, hr₀⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (if_neg hr₀)
    simp_rw [hinner]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> ring
  -- Step B: Relate the filtered sum over f to F n χ
  have hF_rel : (∏ r : R, (freq χ r.1).factorial : ℂ) *
      ∑ f ∈ Finset.univ.filter (fun f : ZMod n → R => ∀ r : R, b f r = freq χ r.1),
        ∏ x : ZMod n, ψ n (-((f x).1 * x)) =
      (n.factorial : ℂ) * F n χ := by
    have hFn : (n.factorial : ℂ) * F n χ =
        ∑ p : Equiv.Perm (ZMod n), ψ n (- ∑ x : ZMod n, χ x * p x) := by
      unfold F
      have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hf]
    rw [hFn]
    let Φ (p : Equiv.Perm (ZMod n)) : ZMod n → R :=
      fun y => ⟨χ (p⁻¹ y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hΦ_mem : ∀ p : Equiv.Perm (ZMod n),
        Φ p ∈ Finset.univ.filter (fun f : ZMod n → R => ∀ r : R, b f r = freq χ r.1) := by
      intro p
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun r => ?_⟩
      refine Finset.card_bij (fun y _ => p⁻¹ y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ] at hy ⊢
        exact congr_arg Subtype.val hy
      · intro y₁ _ y₂ _ h; exact p⁻¹.injective h
      · intro x hx
        refine ⟨p x, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ] at hx ⊢
        ext; simpa using hx
    have hfib_sum := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.filter (fun f : ZMod n → R => ∀ r : R, b f r = freq χ r.1))
      (g := Φ) (fun p _ => hΦ_mem p)
      (fun p : Equiv.Perm (ZMod n) => ψ n (- ∑ x : ZMod n, χ x * p x))
    rw [← hfib_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hf_eq : ∀ r : R, b f r = freq χ r.1 := (Finset.mem_filter.mp hf).2
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : Equiv.Perm (ZMod n) => Φ p = f),
        ψ n (- ∑ x : ZMod n, χ x * p x) = ∏ y : ZMod n, ψ n (-((f y).1 * y)) := by
      intro p hp
      have hpf : Φ p = f := (Finset.mem_filter.mp hp).2
      have hsum_eq : - ∑ x : ZMod n, χ x * p x = ∑ y : ZMod n, -((f y).1 * y) := by
        rw [← Finset.sum_neg_distrib]
        symm
        refine (Equiv.sum_comp p (fun y => -((f y).1 * y))).symm.trans ?_
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx := congr_arg Subtype.val (congr_fun hpf (p x))
        dsimp [Φ] at hx
        simp only [Equiv.symm_apply_apply] at hx
        rw [hx]
      rw [hsum_eq, ψ_sum]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count fiber {p : Perm (ZMod n) // Φ p = f} = ∏ r : R, (freq χ r.1)!
    norm_cast
    let Fib := {p : Equiv.Perm (ZMod n) // Φ p = f}
    let Map := ∀ r : R, {x : ZMod n // χ x = r.1} ≃ {y : ZMod n // f y = r}
    have hfwd_eq : ∀ (g : Map) (r₁ r₂ : R) (hr : r₁ = r₂) (x : ZMod n)
        (hx₁ : χ x = r₁.1) (hx₂ : χ x = r₂.1), (g r₁ ⟨x, hx₁⟩).1 = (g r₂ ⟨x, hx₂⟩).1 := by
      intro _ _ _ hr _ _ _; subst hr; rfl
    have hinv_eq : ∀ (g : Map) (r₁ r₂ : R) (hr : r₁ = r₂) (y : ZMod n)
        (hy₁ : f y = r₁) (hy₂ : f y = r₂), ((g r₁).symm ⟨y, hy₁⟩).1 = ((g r₂).symm ⟨y, hy₂⟩).1 := by
      intro _ _ _ hr _ _ _; subst hr; rfl
    let χR (x : ZMod n) : R := ⟨χ x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
    let e : Fib ≃ Map :=
      { toFun := fun ⟨p, hp⟩ r =>
          { toFun := fun ⟨x, hx⟩ => ⟨p x, by
              have := congr_fun hp (p x)
              dsimp [Φ] at this
              simp only [Equiv.symm_apply_apply] at this
              rw [← this]; exact Subtype.ext hx⟩
            invFun := fun ⟨y, hy⟩ => ⟨p⁻¹ y, by
              have := congr_arg Subtype.val (congr_fun hp y)
              dsimp [Φ] at this
              change χ (p⁻¹ y) = (f y).1 at this
              rw [this, hy]⟩
            left_inv := fun ⟨x, _⟩ => by ext; simp
            right_inv := fun ⟨y, _⟩ => by ext; simp }
        invFun := fun g =>
          ⟨{ toFun := fun x => (g (χR x) ⟨x, rfl⟩).1
             invFun := fun y => ((g (f y)).symm ⟨y, rfl⟩).1
             left_inv := fun x => by
               dsimp only
               set y := (g (χR x) ⟨x, rfl⟩).1
               have hy : f y = χR x := (g (χR x) ⟨x, rfl⟩).2
               rw [hinv_eq g (f y) (χR x) hy y rfl hy]
               exact congr_arg Subtype.val ((g (χR x)).symm_apply_apply ⟨x, rfl⟩)
             right_inv := fun y => by
               dsimp only
               set x := ((g (f y)).symm ⟨y, rfl⟩).1
               have hx : χ x = (f y).1 := ((g (f y)).symm ⟨y, rfl⟩).2
               have hxR : χR x = f y := Subtype.ext hx
               rw [hfwd_eq g (χR x) (f y) hxR x rfl hx]
               exact congr_arg Subtype.val ((g (f y)).apply_symm_apply ⟨y, rfl⟩) }, by
            funext y
            dsimp only [Φ]
            set x := ((g (f y)).symm ⟨y, rfl⟩).1
            have hx : χ x = (f y).1 := ((g (f y)).symm ⟨y, rfl⟩).2
            exact Subtype.ext hx⟩
        left_inv := fun ⟨p, hp⟩ => by
          apply Subtype.ext; ext x; rfl
        right_inv := fun g => by
          funext r; ext ⟨x, hx⟩
          have hxR : χR x = r := Subtype.ext hx
          exact hfwd_eq g (χR x) r hxR x rfl hx }
    have hcardF : (Finset.univ.filter (fun p : Equiv.Perm (ZMod n) => Φ p = f)).card =
        Fintype.card Fib := (Fintype.card_subtype _).symm
    rw [hcardF, Fintype.card_congr e, Fintype.card_pi]
    symm
    refine Finset.prod_congr rfl fun r _ => ?_
    have hc1 : Fintype.card {x : ZMod n // χ x = r.1} = freq χ r.1 := by
      rw [Fintype.card_subtype]; rfl
    have hc2 : Fintype.card {y : ZMod n // f y = r} = freq χ r.1 := by
      rw [Fintype.card_subtype]; exact hf_eq r
    let e₀ : {x : ZMod n // χ x = r.1} ≃ {y : ZMod n // f y = r} :=
      Classical.choice (Fintype.card_eq.mp (hc1.trans hc2.symm))
    have heq_type : ({x : ZMod n // χ x = r.1} ≃ {y : ZMod n // f y = r}) ≃
        Equiv.Perm {x : ZMod n // χ x = r.1} :=
      Equiv.equivCongr (Equiv.refl _) e₀.symm
    rw [Fintype.card_congr heq_type, Fintype.card_perm, hc1]
  -- Combine Steps A and B:
  have hI_eq : I = (∏ r : R, (p_val r : ℂ) ^ freq χ r.1) * (orbitCard n χ : ℂ) * F n χ := by
    have hfac_ne : (∏ r : R, ((freq χ r.1).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ =>
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have horb_eq : (orbitCard n χ : ℂ) * (∏ r : R, ((freq χ r.1).factorial : ℂ)) =
        (n.factorial : ℂ) := by
      rw [← Nat.cast_prod, hprod_fac]
      exact_mod_cast orbitCard_mul_prod_freq_factorial n χ
    rw [hI_eval]
    apply mul_right_cancel₀ hfac_ne
    calc (∏ r : R, (p_val r : ℂ) ^ freq χ r.1) *
          (∑ f ∈ Finset.univ.filter (fun f : ZMod n → R => ∀ r : R, b f r = freq χ r.1),
            ∏ x : ZMod n, ψ n (-((f x).1 * x))) *
          (∏ r : R, (freq χ r.1).factorial : ℂ)
        = (∏ r : R, (p_val r : ℂ) ^ freq χ r.1) *
          ((∏ r : R, (freq χ r.1).factorial : ℂ) *
            ∑ f ∈ Finset.univ.filter (fun f : ZMod n → R => ∀ r : R, b f r = freq χ r.1),
              ∏ x : ZMod n, ψ n (-((f x).1 * x))) := by ring
      _ = (∏ r : R, (p_val r : ℂ) ^ freq χ r.1) * ((n.factorial : ℂ) * F n χ) := by rw [hF_rel]
      _ = (∏ r : R, (p_val r : ℂ) ^ freq χ r.1) * (orbitCard n χ : ℂ) * F n χ *
          (∏ r : R, (freq χ r.1).factorial : ℂ) := by rw [← horb_eq]; ring
  -- Step C: Bound ‖I‖ pointwise via AM-GM and orthogonality
  have hI_norm_le : ‖I‖ ≤ ∏ r : R, (Real.sqrt (p_val r)) ^ freq χ r.1 := by
    have hpt : ∀ θ : R → ZMod M,
        ‖(∏ r : R, z θ r ^ freq χ r.1) *
          ∏ x : ZMod n, ∑ r : R, ψ n (-(r.1 * x)) * star (z θ r)‖ ≤
        ∏ r : R, (Real.sqrt (p_val r)) ^ freq χ r.1 := by
      intro θ
      rw [norm_mul]
      have h1 : ‖∏ r : R, z θ r ^ freq χ r.1‖ = ∏ r : R, (Real.sqrt (p_val r)) ^ freq χ r.1 := by
        rw [norm_prod]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          norm_ψ, mul_one]
      have h2 : ‖∏ x : ZMod n, ∑ r : R, ψ n (-(r.1 * x)) * star (z θ r)‖ ≤ 1 := by
        have hsq : ‖∏ x : ZMod n, ∑ r : R, ψ n (-(r.1 * x)) * star (z θ r)‖ ^ 2 ≤ 1 := by
          rw [norm_prod, ← Finset.prod_pow]
          have hgm := geom_mean_le_arith_mean_pow
            (fun x : ZMod n => ‖∑ r : R, ψ n (-(r.1 * x)) * star (z θ r)‖ ^ 2)
            (fun _ => sq_nonneg _)
          have hsum_orth : ∑ x : ZMod n, ‖∑ r : R, ψ n (-(r.1 * x)) * star (z θ r)‖ ^ 2 = (n : ℝ) := by
            have hC_orth : ∑ x : ZMod n,
                (∑ r : R, ψ n (-(r.1 * x)) * star (z θ r)) *
                  star (∑ s : R, ψ n (-(s.1 * x)) * star (z θ s)) = (n : ℂ) := by
              have hexp_x : ∀ x : ZMod n,
                  (∑ r : R, ψ n (-(r.1 * x)) * star (z θ r)) *
                    star (∑ s : R, ψ n (-(s.1 * x)) * star (z θ s)) =
                  ∑ r : R, ∑ s : R, (star (z θ r) * z θ s) * ψ n ((s.1 - r.1) * x) := by
                intro x
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [star_mul' (ψ n (-(s.1 * x))), star_star, ψ_conj, neg_neg]
                have hadd : ψ n (-(r.1 * x)) * ψ n (s.1 * x) = ψ n ((s.1 - r.1) * x) := by
                  rw [← ψ_add]; congr 1; ring
                calc ψ n (-(r.1 * x)) * star (z θ r) * (ψ n (s.1 * x) * z θ s)
                    = (star (z θ r) * z θ s) * (ψ n (-(r.1 * x)) * ψ n (s.1 * x)) := by ring
                  _ = (star (z θ r) * z θ s) * ψ n ((s.1 - r.1) * x) := by rw [hadd]
              simp_rw [hexp_x]
              rw [Finset.sum_comm]
              have hswap : ∀ r : R, ∑ x : ZMod n, ∑ s : R,
                    (star (z θ r) * z θ s) * ψ n ((s.1 - r.1) * x) =
                  ∑ s : R, (star (z θ r) * z θ s) * ∑ x : ZMod n, ψ n ((s.1 - r.1) * x) := by
                intro r; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
              simp_rw [hswap, sum_ψ_mul]
              have hdiag : ∀ r : R, ∑ s : R,
                    (star (z θ r) * z θ s) * (if s.1 - r.1 = 0 then (n : ℂ) else 0) =
                  (n : ℂ) * (p_val r : ℂ) := by
                intro r
                have heq : ∀ s : R, (s.1 - r.1 = 0) ↔ s = r := by
                  intro s; rw [sub_eq_zero, Subtype.ext_iff]
                simp_rw [heq]
                simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                have hzz : star (z θ r) * z θ r = (p_val r : ℂ) := by
                  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                  have hnz : ‖z θ r‖ = Real.sqrt (p_val r) := by
                    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                      norm_ψ, mul_one]
                  rw [hnz, Real.sq_sqrt (hp_pos r).le]
                rw [hzz, mul_comm]
              simp_rw [hdiag, ← Finset.mul_sum]
              have hsum_p : ∑ r : R, (p_val r : ℂ) = 1 := by
                have hR : ∑ r : R, p_val r = 1 := by
                  simp only [p_val, ← Finset.sum_div]
                  rw [← Nat.cast_sum, hsum_R, div_self hn_pos.ne']
                exact_mod_cast hR
              rw [hsum_p, mul_one]
            have hre := congr_arg Complex.re hC_orth
            rw [Complex.re_sum, Complex.natCast_re] at hre
            rw [← hre]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          rw [hsum_orth, ZMod.card, inv_mul_cancel₀ hn_pos.ne', one_pow] at hgm
          exact hgm
        nlinarith [norm_nonneg (∏ x : ZMod n, ∑ r : R, ψ n (-(r.1 * x)) * star (z θ r))]
      rw [h1]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun r _ => pow_nonneg (Real.sqrt_nonneg _) _) h2
    dsimp only [I]
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hcard_fn : Fintype.card (R → ZMod M) = M ^ k := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
    have hM_pos : (0 : ℝ) < (M : ℝ) ^ k := by positivity
    calc ((M : ℝ) ^ k)⁻¹ * ‖∑ θ : R → ZMod M, _‖
        ≤ ((M : ℝ) ^ k)⁻¹ * ∑ θ : R → ZMod M, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((M : ℝ) ^ k)⁻¹ * ∑ _θ : R → ZMod M, ∏ r : R, (Real.sqrt (p_val r)) ^ freq χ r.1 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => hpt θ) (by positivity)
      _ = ∏ r : R, (Real.sqrt (p_val r)) ^ freq χ r.1 := by
          rw [Finset.sum_const, Finset.card_univ, hcard_fn, nsmul_eq_mul, Nat.cast_pow,
            ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
  -- Step D: Algebraic finish
  have hI_norm_eq : ‖I‖ = (∏ r : R, p_val r ^ freq χ r.1) * (orbitCard n χ : ℝ) * ‖F n χ‖ := by
    rw [hI_eq, norm_mul, norm_mul, norm_prod, Complex.norm_natCast]
    congr 2
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hp_pos r).le]
  rw [hI_norm_eq] at hI_norm_le
  have hsq := pow_le_pow_left₀ (by positivity) hI_norm_le 2
  have hsqrt_sq : (∏ r : R, Real.sqrt (p_val r) ^ freq χ r.1) ^ 2 = ∏ r : R, p_val r ^ freq χ r.1 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (hp_pos r).le]
  rw [hsqrt_sq] at hsq
  have hP_pos : 0 < ∏ r : R, p_val r ^ freq χ r.1 :=
    Finset.prod_pos fun r _ => pow_pos (hp_pos r) _
  have hcancel : (∏ r : R, p_val r ^ freq χ r.1) * (orbitCard n χ : ℝ) ^ 2 * ‖F n χ‖ ^ 2 ≤ 1 := by
    have h1 : (∏ r : R, p_val r ^ freq χ r.1) *
        ((∏ r : R, p_val r ^ freq χ r.1) * (orbitCard n χ : ℝ) ^ 2 * ‖F n χ‖ ^ 2) ≤
        (∏ r : R, p_val r ^ freq χ r.1) * 1 := by
      linarith [show ((∏ r : R, p_val r ^ freq χ r.1) * (orbitCard n χ : ℝ) * ‖F n χ‖) ^ 2 =
        (∏ r : R, p_val r ^ freq χ r.1) *
          ((∏ r : R, p_val r ^ freq χ r.1) * (orbitCard n χ : ℝ) ^ 2 * ‖F n χ‖ ^ 2) by ring]
    exact le_of_mul_le_mul_left h1 hP_pos
  have hP_eq : ∏ r : R, p_val r ^ freq χ r.1 = (∏ r : R, (freq χ r.1 : ℝ) ^ freq χ r.1) / (n : ℝ) ^ n := by
    simp only [p_val, div_pow, Finset.prod_div_distrib]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum, hsum_R]
  have horb_fac : (orbitCard n χ : ℝ) * (∏ r : R, ((freq χ r.1).factorial : ℝ)) = (n.factorial : ℝ) := by
    have h := orbitCard_mul_prod_freq_factorial n χ
    rw [← hprod_fac] at h
    exact_mod_cast h
  have horb_pos : (0 : ℝ) < orbitCard n χ := Nat.cast_pos.mpr (orbitCard_pos n χ)
  have hfac_prod_pos : 0 < ∏ r : R, ((freq χ r.1).factorial : ℝ) :=
    Finset.prod_pos fun r _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ha_pow_pos : 0 < ∏ r : R, (freq χ r.1 : ℝ) ^ freq χ r.1 :=
    Finset.prod_pos fun r _ => pow_pos (Nat.cast_pos.mpr (hfreq_pos r)) _
  have hratio : ‖F n χ‖ ^ 2 * (orbitCard n χ : ℝ) ≤
      ((n : ℝ) ^ n / (n.factorial : ℝ)) *
        ∏ r : R, ((freq χ r.1).factorial : ℝ) / (freq χ r.1 : ℝ) ^ freq χ r.1 := by
    rw [hP_eq] at hcancel
    have h1 : ‖F n χ‖ ^ 2 * (orbitCard n χ : ℝ) * (orbitCard n χ : ℝ) *
        (∏ r : R, (freq χ r.1 : ℝ) ^ freq χ r.1) ≤ (n : ℝ) ^ n := by
      have h2 := (mul_le_mul_iff_of_pos_right (pow_pos hn_pos n)).mpr hcancel
      have h3 : (∏ r : R, (freq χ r.1 : ℝ) ^ freq χ r.1) / (n : ℝ) ^ n *
          (orbitCard n χ : ℝ) ^ 2 * ‖F n χ‖ ^ 2 * (n : ℝ) ^ n =
          ‖F n χ‖ ^ 2 * (orbitCard n χ : ℝ) * (orbitCard n χ : ℝ) *
            (∏ r : R, (freq χ r.1 : ℝ) ^ freq χ r.1) := by
        field_simp [(pow_pos hn_pos n).ne']
      linarith
    rw [Finset.prod_div_distrib, ← horb_fac]
    have hden_pos : 0 < (orbitCard n χ : ℝ) * (∏ r : R, ((freq χ r.1).factorial : ℝ)) *
        (∏ r : R, (freq χ r.1 : ℝ) ^ freq χ r.1) := by positivity
    have hrhs_eq : (n : ℝ) ^ n / ((orbitCard n χ : ℝ) * ∏ r : R, ((freq χ r.1).factorial : ℝ)) *
        ((∏ r : R, ((freq χ r.1).factorial : ℝ)) / ∏ r : R, (freq χ r.1 : ℝ) ^ freq χ r.1) =
        (n : ℝ) ^ n / ((orbitCard n χ : ℝ) * ∏ r : R, (freq χ r.1 : ℝ) ^ freq χ r.1) := by
      field_simp [horb_pos.ne', hfac_prod_pos.ne', ha_pow_pos.ne']
    rw [hrhs_eq, le_div_iff₀ (mul_pos horb_pos ha_pow_pos)]
    linarith
  have hprod_bound : ∏ r : R, ((freq χ r.1).factorial : ℝ) / (freq χ r.1 : ℝ) ^ freq χ r.1 ≤
      Real.exp (-(n : ℝ)) * (Real.exp 1) ^ k * ∏ r : R, (freq χ r.1 : ℝ) := by
    have hterm : ∀ r : R, ((freq χ r.1).factorial : ℝ) / (freq χ r.1 : ℝ) ^ freq χ r.1 ≤
        (Real.exp 1 * (freq χ r.1 : ℝ)) / (Real.exp 1) ^ freq χ r.1 := by
      intro r
      have hfa := factorial_le_e_mul_self_mul_pow (freq χ r.1) (hfreq_pos r)
      rw [div_pow] at hfa
      rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (hfreq_pos r)) _) (pow_pos (Real.exp_pos 1) _)]
      have h2 := (mul_le_mul_iff_of_pos_right (pow_pos (Real.exp_pos 1) (freq χ r.1))).mpr hfa
      have h3 : Real.exp 1 * (freq χ r.1 : ℝ) *
          ((freq χ r.1 : ℝ) ^ freq χ r.1 / Real.exp 1 ^ freq χ r.1) * Real.exp 1 ^ freq χ r.1 =
          Real.exp 1 * (freq χ r.1 : ℝ) * (freq χ r.1 : ℝ) ^ freq χ r.1 := by
        field_simp [(pow_pos (Real.exp_pos 1) (freq χ r.1)).ne']
      linarith
    calc ∏ r : R, ((freq χ r.1).factorial : ℝ) / (freq χ r.1 : ℝ) ^ freq χ r.1
        ≤ ∏ r : R, ((Real.exp 1 * (freq χ r.1 : ℝ)) / (Real.exp 1) ^ freq χ r.1) :=
          Finset.prod_le_prod (fun r _ => by positivity) (fun r _ => hterm r)
      _ = (∏ r : R, (Real.exp 1 * (freq χ r.1 : ℝ))) / ∏ r : R, (Real.exp 1) ^ freq χ r.1 := by
          rw [Finset.prod_div_distrib]
      _ = ((Real.exp 1) ^ k * ∏ r : R, (freq χ r.1 : ℝ)) / Real.exp n := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.prod_pow_eq_pow_sum, hsum_R]
          rw [show (Real.exp 1) ^ n = Real.exp n by rw [← Real.exp_nat_mul, mul_one]]
      _ = Real.exp (-(n : ℝ)) * (Real.exp 1) ^ k * ∏ r : R, (freq χ r.1 : ℝ) := by
          rw [Real.exp_neg]; ring
  have hamgm_a : ∏ r : R, (freq χ r.1 : ℝ) ≤ ((n : ℝ) / (k : ℝ)) ^ k := by
    have hgm := geom_mean_le_arith_mean_pow (fun r : R => (freq χ r.1 : ℝ))
      (fun r => Nat.cast_nonneg _)
    rw [Fintype.card_coe, ← Nat.cast_sum, hsum_R, inv_mul_eq_div] at hgm
    exact hgm
  calc ‖F n χ‖ ^ 2 * (orbitCard n χ : ℝ)
      ≤ ((n : ℝ) ^ n / (n.factorial : ℝ)) *
          ∏ r : R, ((freq χ r.1).factorial : ℝ) / (freq χ r.1 : ℝ) ^ freq χ r.1 := hratio
    _ ≤ Real.exp n * (Real.exp (-(n : ℝ)) * (Real.exp 1) ^ k * ∏ r : R, (freq χ r.1 : ℝ)) :=
        mul_le_mul (pow_div_factorial_le_exp n) hprod_bound (by positivity) (Real.exp_pos _).le
    _ = (Real.exp 1) ^ k * ∏ r : R, (freq χ r.1 : ℝ) := by
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ (Real.exp 1) ^ k * ((n : ℝ) / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left hamgm_a (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow, mul_div_assoc]

lemma factorial_mul_factorial_le (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    u.factorial * v.factorial ≤ (u + v - 1).factorial := by
  induction v with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ j =>
      have hj : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      have hih := ih hj
      have hle : j + 2 ≤ u + (j + 1) := by omega
      have hsub : u + (j + 1) - 1 + 1 = u + (j + 1) := by omega
      calc u.factorial * (j + 2).factorial
          = (j + 2) * (u.factorial * (j + 1).factorial) := by rw [Nat.factorial_succ]; ring
        _ ≤ (u + (j + 1)) * (u + (j + 1) - 1).factorial := Nat.mul_le_mul hle hih
        _ = (u + (j + 2) - 1).factorial := by
            have h1 : u + (j + 2) - 1 = (u + (j + 1) - 1) + 1 := by omega
            rw [h1, Nat.factorial_succ, hsub]

lemma prod_factorial_le_sum_sub_card_add_one {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (a : α → ℕ) (ha : ∀ x ∈ s, 1 ≤ a x) :
    ∏ x ∈ s, (a x).factorial ≤ (∑ x ∈ s, a x - s.card + 1).factorial := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs, Finset.card_insert_of_notMem hxs]
    by_cases hsne : s.Nonempty
    · have hih := ih hsne (fun y hy => ha y (Finset.mem_insert_of_mem hy))
      have hax : 1 ≤ a x := ha x (Finset.mem_insert_self x s)
      have hsum_ge : s.card ≤ ∑ y ∈ s, a y := by
        calc s.card = ∑ _y ∈ s, 1 := by simp
          _ ≤ ∑ y ∈ s, a y := Finset.sum_le_sum fun y hy => ha y (Finset.mem_insert_of_mem hy)
      have h1 : (a x).factorial * (∑ y ∈ s, a y - s.card + 1).factorial ≤
          (a x + (∑ y ∈ s, a y - s.card + 1) - 1).factorial :=
        factorial_mul_factorial_le _ _ hax (by omega)
      have h2 : a x + (∑ y ∈ s, a y - s.card + 1) - 1 = a x + ∑ y ∈ s, a y - (s.card + 1) + 1 := by
        omega
      rw [← h2]
      exact (Nat.mul_le_mul_left _ hih).trans h1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hsne]
      have hax : 1 ≤ a x := ha x (Finset.mem_insert_self x s)
      simp [Nat.sub_add_cancel hax]

lemma x_mul_log_div_mono {x y n : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyn : y ≤ n) :
    x * Real.log (Real.exp 1 * n / x) ≤ y * Real.log (Real.exp 1 * n / y) := by
  have hy : 0 < y := hx.trans_le hxy
  have hn : 0 < n := hy.trans_le hyn
  have h1 : Real.log (Real.exp 1 * n / x) = 1 + Real.log n - Real.log x := by
    rw [Real.log_div (by positivity) hx.ne', Real.log_mul (Real.exp_pos 1).ne' hn.ne', Real.log_exp]
  have h2 : Real.log (Real.exp 1 * n / y) = 1 + Real.log n - Real.log y := by
    rw [Real.log_div (by positivity) hy.ne', Real.log_mul (Real.exp_pos 1).ne' hn.ne', Real.log_exp]
  rw [h1, h2]
  have hlog_yx : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have hlog_yx' : Real.log y - Real.log x ≤ (y - x) / x := by
    rw [← Real.log_div hy.ne' hx.ne']
    have : y / x - 1 = (y - x) / x := by field_simp [hx.ne']
    linarith
  have hxlog : x * (Real.log y - Real.log x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left hlog_yx' hx.le
    rwa [mul_div_cancel₀ _ hx.ne'] at this
  have hlog_ny : 0 ≤ Real.log n - Real.log y := by
    linarith [Real.log_le_log hy hyn]
  nlinarith

lemma srh_error_eventually (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ χ : ZMod n → ZMod n,
      (orbitCard n χ : ℝ) ≤ Real.exp (10 * n) →
      ((Real.exp 1 * (n : ℝ) / ((Finset.univ.image χ).card : ℝ)) ^ (Finset.univ.image χ).card) ≤
        Real.exp (η * n) := by
  -- Choose N large enough so log(n/2) ≥ 22, and 11/log(n/2) * log(e * log(n/2) / 11) ≤ η
  have htend : Filter.Tendsto (fun n : ℕ =>
      (11 / Real.log ((n : ℝ) / 2)) * Real.log (Real.exp 1 * Real.log ((n : ℝ) / 2) / 11))
      Filter.atTop (nhds 0) := by
    have hlog : Filter.Tendsto (fun n : ℕ => Real.log ((n : ℝ) / 2)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp
        (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
    have h0 : Filter.Tendsto (fun u : ℝ => (11 / u) * Real.log (Real.exp 1 * u / 11))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun u : ℝ => Real.log u / u) Filter.atTop (nhds 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have h2 : Filter.Tendsto (fun u : ℝ => (11 * Real.log (Real.exp 1 / 11)) / u)
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have hsum := (h1.const_mul 11).add h2
      rw [mul_zero, add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      have hmul : Real.exp 1 * u / 11 = (Real.exp 1 / 11) * u := by ring
      rw [hmul, Real.log_mul (by positivity) hu.ne']
      ring
    exact h0.comp hlog
  have hev := (htend.eventually (gt_mem_nhds hη)).and
    ((Real.tendsto_log_atTop.comp
      (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)).eventually
        (Filter.eventually_ge_atTop (22 : ℝ)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₀ 100, fun n _ hn χ horb => ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn100 : 100 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hη_n, hlog22⟩ := hN₀ n hnN₀
  dsimp only [Function.comp_def] at hlog22
  set R := Finset.univ.image χ
  set k := R.card
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨χ 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hk_le_n : k ≤ n := by
    have := Finset.card_le_univ R; simpa [ZMod.card] using this
  have hfreq_pos : ∀ r ∈ R, 1 ≤ freq χ r := by
    intro r hr; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
  have hsum_R : ∑ r ∈ R, freq χ r = n := by
    calc ∑ r ∈ R, freq χ r
        = ∑ r ∈ Finset.univ, freq χ r := by
          refine Finset.sum_subset (Finset.subset_univ R) fun r _ hr => ?_
          rw [freq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ hx; exact hr (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
      _ = n := sum_freq n χ
  have hprod_le : ∏ r : ZMod n, (freq χ r).factorial ≤ (n - k + 1).factorial := by
    have heq : ∏ r : ZMod n, (freq χ r).factorial = ∏ r ∈ R, (freq χ r).factorial := by
      symm
      refine Finset.prod_subset (Finset.subset_univ R) fun r _ hr => ?_
      have : freq χ r = 0 := by
        rw [freq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hx; exact hr (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
      rw [this, Nat.factorial_zero]
    rw [heq]
    have hpf := prod_factorial_le_sum_sub_card_add_one R (Finset.card_pos.mp hk_pos) (freq χ) hfreq_pos
    rwa [hsum_R] at hpf
  have hdesc_le : ((n.descFactorial (k - 1)) : ℝ) ≤ (orbitCard n χ : ℝ) := by
    have hmul := orbitCard_mul_prod_freq_factorial n χ
    have hdesc_eq : n.descFactorial (k - 1) * (n - k + 1).factorial = n.factorial := by
      have h1 : n - (k - 1) = n - k + 1 := by omega
      rw [← h1, Nat.descFactorial_eq_div (by omega)]
      exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
    have hnat : n.descFactorial (k - 1) ≤ orbitCard n χ := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (n - k + 1))
      rw [hdesc_eq, ← hmul]
      exact Nat.mul_le_mul_left _ hprod_le
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < n := by positivity
  -- Show k ≤ 11 * n / log(n/2)
  have hk_bound : (k : ℝ) ≤ 11 * (n : ℝ) / Real.log ((n : ℝ) / 2) := by
    have hhalf_ge : ∀ m : ℕ, 2 * m ≤ n → ((n : ℝ) / 2) ^ m ≤ (n.descFactorial m : ℝ) := by
      intro m hm
      have hnat : ∀ j : ℕ, j ≤ m → ((n : ℝ) / 2) ^ j ≤ (n.descFactorial j : ℝ) := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ, Nat.descFactorial_succ, Nat.cast_mul]
          have hnj : (n : ℝ) / 2 ≤ ((n - j : ℕ) : ℝ) := by
            have : n ≤ 2 * (n - j) := by omega
            have : (n : ℝ) ≤ 2 * ((n - j : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          calc ((n : ℝ) / 2) ^ j * ((n : ℝ) / 2)
              ≤ (n.descFactorial j : ℝ) * ((n - j : ℕ) : ℝ) :=
                mul_le_mul (ih (by omega)) hnj (by positivity) (by positivity)
            _ = ((n - j : ℕ) : ℝ) * (n.descFactorial j : ℝ) := mul_comm _ _
      exact hnat m le_rfl
    have h2k_le : 2 * (k - 1) ≤ n := by
      by_contra hgt
      push Not at hgt
      set m := n / 2
      have hm_le : m ≤ k - 1 := by omega
      have h2m : 2 * m ≤ n := by omega
      have hmono : n.descFactorial m ≤ n.descFactorial (k - 1) := by
        have h1 : n.descFactorial m * (n - m).factorial = n.factorial := by
          rw [Nat.descFactorial_eq_div (by omega)]
          exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
        have h2 : n.descFactorial (k - 1) * (n - (k - 1)).factorial = n.factorial := by
          rw [Nat.descFactorial_eq_div (by omega)]
          exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
        apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (n - (k - 1)))
        rw [h2, ← h1]
        exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have hpow_le : ((n : ℝ) / 2) ^ m ≤ Real.exp (10 * n) :=
        (hhalf_ge m h2m).trans ((Nat.cast_le.mpr hmono).trans (hdesc_le.trans horb))
      have hlog_ineq : (m : ℝ) * Real.log ((n : ℝ) / 2) ≤ 10 * n := by
        have h := Real.log_le_log (by positivity) hpow_le
        rwa [Real.log_pow, Real.log_exp] at h
      have hm_ge : (n : ℝ) / 2 - 1 ≤ (m : ℝ) := by
        have : n ≤ 2 * m + 1 := by omega
        have : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hmr : (m : ℝ) * Real.log ((n : ℝ) / 2) ≥ ((n : ℝ) / 2 - 1) * 22 := by
        nlinarith
      have : (n : ℝ) ≥ 100 := by exact_mod_cast hn100
      linarith
    have hpow_le : ((n : ℝ) / 2) ^ (k - 1) ≤ Real.exp (10 * n) :=
      (hhalf_ge (k - 1) h2k_le).trans (hdesc_le.trans horb)
    have hlog_ineq : ((k - 1 : ℕ) : ℝ) * Real.log ((n : ℝ) / 2) ≤ 10 * n := by
      have h := Real.log_le_log (by positivity) hpow_le
      rwa [Real.log_pow, Real.log_exp] at h
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
    rw [hk_sub] at hlog_ineq
    have hlog_le_n : Real.log ((n : ℝ) / 2) ≤ (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 2 by positivity)
      linarith
    have hlog_pos : 0 < Real.log ((n : ℝ) / 2) := by linarith
    rw [le_div_iff₀ hlog_pos]
    linarith
  have hk_r_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hy_le_n : 11 * (n : ℝ) / Real.log ((n : ℝ) / 2) ≤ (n : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlog_bound : (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k : ℝ)) ≤ η * (n : ℝ) := by
    have h1 := x_mul_log_div_mono hk_r_pos hk_bound hy_le_n
    have hsimp : Real.exp 1 * (n : ℝ) / (11 * (n : ℝ) / Real.log ((n : ℝ) / 2)) =
        Real.exp 1 * Real.log ((n : ℝ) / 2) / 11 := by
      field_simp [hn_pos.ne', (show Real.log ((n : ℝ) / 2) ≠ 0 by linarith)]
    rw [hsimp] at h1
    have h2 : 11 * (n : ℝ) / Real.log ((n : ℝ) / 2) *
        Real.log (Real.exp 1 * Real.log ((n : ℝ) / 2) / 11) =
        ((11 / Real.log ((n : ℝ) / 2)) * Real.log (Real.exp 1 * Real.log ((n : ℝ) / 2) / 11)) *
          (n : ℝ) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hη_n.le hn_pos.le)
  have hbase_pos : 0 < Real.exp 1 * (n : ℝ) / (k : ℝ) := by positivity
  rw [← Real.exp_log (pow_pos hbase_pos k), Real.log_pow]
  exact Real.exp_le_exp.mpr hlog_bound

-- Lemma 6.1: Orbit count bound
lemma choose_le_exp_pow (N T : ℕ) (hT : 1 ≤ T) (_hTN : T ≤ N) :
    (N.choose T : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (T : ℝ)) ^ T := by
  have hdesc : (N.choose T : ℝ) * (T.factorial : ℝ) ≤ (N : ℝ) ^ T := by
    have h1 : N.choose T * T.factorial = N.descFactorial T := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : N.descFactorial T ≤ N ^ T := Nat.descFactorial_le_pow N T
    exact_mod_cast (h1.le.trans h2)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTf_pos : (0 : ℝ) < T.factorial := Nat.cast_pos.mpr (Nat.factorial_pos T)
  have h1 : (N.choose T : ℝ) ≤ (N : ℝ) ^ T / (T.factorial : ℝ) :=
    (le_div_iff₀ hTf_pos).mpr hdesc
  have h2 := pow_div_factorial_le_exp T
  calc (N.choose T : ℝ)
      ≤ (N : ℝ) ^ T / (T.factorial : ℝ) := h1
    _ = ((T : ℝ) ^ T / (T.factorial : ℝ)) * ((N : ℝ) / (T : ℝ)) ^ T := by
        rw [div_pow]; field_simp [(pow_pos hT_pos T).ne', hTf_pos.ne']
    _ ≤ Real.exp T * ((N : ℝ) / (T : ℝ)) ^ T :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (Real.exp 1 * (N : ℝ) / (T : ℝ)) ^ T := by
        rw [show Real.exp (T : ℝ) = (Real.exp 1) ^ T by rw [← Real.exp_nat_mul, mul_one],
          ← mul_pow, mul_div_assoc]

lemma num_orbits_le_exp (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n →
      ((Finset.univ.filter (fun χ : ZMod n → ZMod n => (orbitCard n χ : ℝ) ≤ Real.exp (10 * n))).image
        (fun χ => freq χ)).card ≤ Real.exp (η * n) := by
  -- Pick δ ∈ (0, 1/2) such that δ * log (2 * e / δ) ≤ η / 2
  have hlim : Filter.Tendsto (fun δ : ℝ => δ * Real.log (2 * Real.exp 1 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => Real.log (2 * Real.exp 1 * u) / u)
        Filter.atTop (nhds 0) := by
      have ha : Filter.Tendsto (fun u : ℝ => Real.log u / u) Filter.atTop (nhds 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have hb : Filter.Tendsto (fun u : ℝ => Real.log (2 * Real.exp 1) / u) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have hs := ha.add hb
      rw [add_zero] at hs
      refine hs.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      rw [Real.log_mul (by positivity) hu.ne']; ring
    have hinv : Filter.Tendsto (fun δ : ℝ => δ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero
    refine (h1.comp hinv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    simp only [Function.comp_def, div_eq_mul_inv, inv_inv]
    ring
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ * Real.log (2 * Real.exp 1 / δ) ≤ η / 2 := by
    have hev := hlim.eventually (gt_mem_nhds (half_pos hη))
    have hmem := eventually_nhdsWithin_iff.mp hev
    rw [Metric.eventually_nhds_iff] at hmem
    obtain ⟨r, hr, hball⟩ := hmem
    set δ := min (r / 2) (1 / 2 : ℝ)
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (by norm_num)
    have hδ_lt : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    exact ⟨δ, hδ_pos, min_le_right _ _, (hball hδ_lt hδ_pos).le⟩
  obtain ⟨δ, hδ_pos, hδ_half, hδ_ent⟩ := hδ_ex
  set K : ℕ := Nat.floor (Real.exp (11 / δ))
  -- For large n, (n + 1)^(2 * K) ≤ exp((η / 2) * n)
  have hpoly : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ (2 * K)) / Real.exp ((η / 2) * n))
      Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * K)
    have h2 : Filter.Tendsto (fun n : ℕ =>
        ((η / 2) * ((n : ℝ) + 1)) ^ (2 * K) * Real.exp (-((η / 2) * ((n : ℝ) + 1))))
        Filter.atTop (nhds 0) :=
      h1.comp ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (half_pos hη))
    have hc : Filter.Tendsto (fun n : ℕ =>
        ((η / 2) ^ (2 * K))⁻¹ * Real.exp (η / 2) *
          (((η / 2) * ((n : ℝ) + 1)) ^ (2 * K) * Real.exp (-((η / 2) * ((n : ℝ) + 1)))))
        Filter.atTop (nhds 0) := by
      simpa using h2.const_mul (((η / 2) ^ (2 * K))⁻¹ * Real.exp (η / 2))
    refine hc.congr' (Filter.Eventually.of_forall fun n => ?_)
    have hη2 : (η / 2 : ℝ) ≠ 0 := (half_pos hη).ne'
    have hexp_eq : Real.exp (η / 2) * Real.exp (-((η / 2) * ((n : ℝ) + 1))) =
        (Real.exp ((η / 2) * n))⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    rw [mul_pow]
    calc ((η / 2) ^ (2 * K))⁻¹ * Real.exp (η / 2) *
          ((η / 2) ^ (2 * K) * ((n : ℝ) + 1) ^ (2 * K) * Real.exp (-((η / 2) * ((n : ℝ) + 1))))
        = (((η / 2) ^ (2 * K))⁻¹ * (η / 2) ^ (2 * K)) * ((n : ℝ) + 1) ^ (2 * K) *
            (Real.exp (η / 2) * Real.exp (-((η / 2) * ((n : ℝ) + 1)))) := by ring
      _ = ((n : ℝ) + 1) ^ (2 * K) / Real.exp ((η / 2) * n) := by
          rw [inv_mul_cancel₀ (pow_ne_zero _ hη2), one_mul, hexp_eq, div_eq_mul_inv]
          ring
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hpoly.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max N₀ 2, fun n _ hn => ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hpoly_n : ((n + 1 : ℝ) ^ (2 * K)) ≤ Real.exp ((η / 2) * n) := by
    have := hN₀ n hnN₀
    exact (div_lt_one (Real.exp_pos _)).mp this |>.le
  set S := (Finset.univ.filter (fun χ : ZMod n → ZMod n => (orbitCard n χ : ℝ) ≤ Real.exp (10 * n))).image
    (fun χ => freq χ)
  set T : ℕ := Nat.floor (δ * (n : ℝ))
  -- For every a ∈ S, let B(a) = {r | a r > exp(-11/δ) * n}. Show |B(a)| ≤ K and ∑_{r ∉ B(a)} a r ≤ T.
  let isBig (a : ZMod n → ℕ) (r : ZMod n) : Prop := Real.exp (-(11 / δ)) * (n : ℝ) < (a r : ℝ)
  have hprop : ∀ a ∈ S,
      (Finset.univ.filter (isBig a)).card ≤ K ∧
      ∑ r ∈ Finset.univ.filter (fun r => ¬ isBig a r), a r ≤ T := by
    intro a ha
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp ha
    have horb : (orbitCard n χ : ℝ) ≤ Real.exp (10 * n) := (Finset.mem_filter.mp hχ).2
    set B := Finset.univ.filter (isBig (freq χ))
    set t := ∑ r ∈ Finset.univ.filter (fun r => ¬ isBig (freq χ) r), freq χ r
    constructor
    · -- |B| ≤ K
      have hsumB : (B.card : ℝ) * (Real.exp (-(11 / δ)) * (n : ℝ)) ≤ (n : ℝ) := by
        calc (B.card : ℝ) * (Real.exp (-(11 / δ)) * (n : ℝ))
            = ∑ _r ∈ B, (Real.exp (-(11 / δ)) * (n : ℝ)) := by simp
          _ ≤ ∑ r ∈ B, (freq χ r : ℝ) :=
              Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2.le
          _ ≤ ∑ r : ZMod n, (freq χ r : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
          _ = (n : ℝ) := by rw [← Nat.cast_sum, sum_freq]
      have hn_pos : (0 : ℝ) < n := by positivity
      have hB_le : (B.card : ℝ) ≤ Real.exp (11 / δ) := by
        have h1 : (B.card : ℝ) * Real.exp (-(11 / δ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hsumB (inv_pos.mpr hn_pos).le
          have h2 : (B.card : ℝ) * (Real.exp (-(11 / δ)) * (n : ℝ)) * (n : ℝ)⁻¹ =
              (B.card : ℝ) * Real.exp (-(11 / δ)) := by field_simp [hn_pos.ne']
          rw [h2, mul_inv_cancel₀ hn_pos.ne'] at this; exact this
        rw [Real.exp_neg] at h1
        exact (mul_inv_le_iff₀ (Real.exp_pos _)).mp h1 |>.trans (by rw [one_mul])
      exact Nat.le_floor hB_le
    · -- t ≤ T
      have hfac_lower : Real.exp (-(11 : ℝ) * n) * (n : ℝ) ^ n ≤
          ∏ r : ZMod n, ((freq χ r).factorial : ℝ) := by
        have h1 : (n : ℝ) ^ n / Real.exp n ≤ (n.factorial : ℝ) := by
          have h := pow_div_factorial_le_exp n
          rw [div_le_iff₀ (Real.exp_pos _)]
          have := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp h
          linarith
        have h2 : (orbitCard n χ : ℝ) * ∏ r : ZMod n, ((freq χ r).factorial : ℝ) = (n.factorial : ℝ) := by
          exact_mod_cast orbitCard_mul_prod_freq_factorial n χ
        have h3 : Real.exp (-(10 : ℝ) * n) * (n.factorial : ℝ) ≤
            ∏ r : ZMod n, ((freq χ r).factorial : ℝ) := by
          rw [← h2, show -(10 : ℝ) * n = -(10 * n) by ring, Real.exp_neg]
          have hpn : (0 : ℝ) ≤ ∏ r : ZMod n, ((freq χ r).factorial : ℝ) :=
            Finset.prod_nonneg fun r _ => Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_right horb hpn
          exact (inv_mul_le_iff₀ (Real.exp_pos (10 * n))).mpr (by linarith)
        calc Real.exp (-(11 : ℝ) * n) * (n : ℝ) ^ n
            = Real.exp (-(10 : ℝ) * n) * ((n : ℝ) ^ n / Real.exp n) := by
              rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm ((n : ℝ) ^ n), ← mul_assoc,
                ← Real.exp_add]
              congr 2; ring
          _ ≤ Real.exp (-(10 : ℝ) * n) * (n.factorial : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ ≤ ∏ r : ZMod n, ((freq χ r).factorial : ℝ) := h3
      have hfac_upper : ∏ r : ZMod n, ((freq χ r).factorial : ℝ) ≤
          Real.exp (-(11 / δ) * (t : ℝ)) * (n : ℝ) ^ n := by
        have hpow_le : ∀ r : ZMod n, ((freq χ r).factorial : ℝ) ≤ (freq χ r : ℝ) ^ freq χ r := by
          intro r; exact_mod_cast Nat.factorial_le_pow (freq χ r)
        have hsplit : ∏ r : ZMod n, (freq χ r : ℝ) ^ freq χ r =
            (∏ r ∈ Finset.univ.filter (fun r => ¬ isBig (freq χ) r), (freq χ r : ℝ) ^ freq χ r) *
            (∏ r ∈ B, (freq χ r : ℝ) ^ freq χ r) := by
          rw [mul_comm]
          exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (isBig (freq χ)) _).symm
        have hsmall : ∏ r ∈ Finset.univ.filter (fun r => ¬ isBig (freq χ) r),
            (freq χ r : ℝ) ^ freq χ r ≤ (Real.exp (-(11 / δ)) * (n : ℝ)) ^ t := by
          calc ∏ r ∈ Finset.univ.filter (fun r => ¬ isBig (freq χ) r), (freq χ r : ℝ) ^ freq χ r
              ≤ ∏ r ∈ Finset.univ.filter (fun r => ¬ isBig (freq χ) r),
                  (Real.exp (-(11 / δ)) * (n : ℝ)) ^ freq χ r := by
                refine Finset.prod_le_prod (fun _ _ => by positivity) fun r hr => ?_
                have hle : (freq χ r : ℝ) ≤ Real.exp (-(11 / δ)) * (n : ℝ) :=
                  not_lt.mp (Finset.mem_filter.mp hr).2
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle _
            _ = (Real.exp (-(11 / δ)) * (n : ℝ)) ^ t := by
                rw [← Finset.prod_pow_eq_pow_sum]
        have hbig : ∏ r ∈ B, (freq χ r : ℝ) ^ freq χ r ≤ (n : ℝ) ^ (∑ r ∈ B, freq χ r) := by
          calc ∏ r ∈ B, (freq χ r : ℝ) ^ freq χ r
              ≤ ∏ r ∈ B, (n : ℝ) ^ freq χ r := by
                refine Finset.prod_le_prod (fun _ _ => by positivity) fun r _ => ?_
                have hle : freq χ r ≤ n := by
                  have := Finset.card_le_univ (Finset.univ.filter (fun x : ZMod n => χ x = r))
                  simpa [freq, ZMod.card] using this
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) _
            _ = (n : ℝ) ^ (∑ r ∈ B, freq χ r) := by rw [← Finset.prod_pow_eq_pow_sum]
        have hsum_split : t + ∑ r ∈ B, freq χ r = n := by
          rw [add_comm]
          have := Finset.sum_filter_add_sum_filter_not Finset.univ (isBig (freq χ)) (freq χ)
          rwa [sum_freq] at this
        calc ∏ r : ZMod n, ((freq χ r).factorial : ℝ)
            ≤ ∏ r : ZMod n, (freq χ r : ℝ) ^ freq χ r :=
              Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun r _ => hpow_le r)
          _ = (∏ r ∈ Finset.univ.filter (fun r => ¬ isBig (freq χ) r), (freq χ r : ℝ) ^ freq χ r) *
              (∏ r ∈ B, (freq χ r : ℝ) ^ freq χ r) := hsplit
          _ ≤ (Real.exp (-(11 / δ)) * (n : ℝ)) ^ t * (n : ℝ) ^ (∑ r ∈ B, freq χ r) :=
              mul_le_mul hsmall hbig (by positivity) (by positivity)
          _ = Real.exp (-(11 / δ) * (t : ℝ)) * (n : ℝ) ^ n := by
              rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← pow_add, hsum_split, mul_comm (t : ℝ)]
      have hcomp := hfac_lower.trans hfac_upper
      have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
      have hexp_le : Real.exp (-(11 : ℝ) * n) ≤ Real.exp (-(11 / δ) * (t : ℝ)) :=
        le_of_mul_le_mul_right hcomp hn_pow_pos
      have hineq : -(11 : ℝ) * n ≤ -(11 / δ) * (t : ℝ) := Real.exp_le_exp.mp hexp_le
      have ht_le : (t : ℝ) ≤ δ * (n : ℝ) := by
        have h1 : (11 / δ) * (t : ℝ) ≤ 11 * (n : ℝ) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hδ_pos.le
        have h3 : δ * (11 / δ * (t : ℝ)) = 11 * (t : ℝ) := by field_simp [hδ_pos.ne']
        linarith
      exact Nat.le_floor ht_le
  -- Bound |S| by injecting S into (Fin K → Option (ZMod n × Fin (n + 1))) × powersetCard n (Fin (n + T))
  set BigType := Fin K → Option (ZMod n × Fin (n + 1))
  set SmallSet := (Finset.univ : Finset (Fin (n + T))).powersetCard n
  have hS_card : S.card ≤ Fintype.card BigType * SmallSet.card := by
    -- Build an explicit map S → BigType × SmallSet that is injective on S
    have hBig_ex : ∀ a (ha : a ∈ S), ∃ f : BigType, ∀ r : ZMod n,
        (isBig a r → ∃ j : Fin K, f j = some (r, ⟨a r, by
          obtain ⟨χ, _, rfl⟩ := Finset.mem_image.mp ha
          have : freq χ r ≤ n := by
            have := Finset.card_le_univ (Finset.univ.filter (fun x : ZMod n => χ x = r))
            simpa [freq, ZMod.card] using this
          omega⟩)) ∧
        (∀ j : Fin K, ∀ v : Fin (n + 1), f j = some (r, v) → isBig a r ∧ a r = v.1) := by
      intro a ha
      set B := Finset.univ.filter (isBig a)
      have hBK : B.card ≤ K := (hprop a ha).1
      obtain ⟨eB⟩ := Fintype.card_eq.mp (Fintype.card_coe B |>.trans (Fintype.card_fin B.card).symm)
      have ha_le : ∀ r : ZMod n, a r ≤ n := by
        intro r; obtain ⟨χ, _, rfl⟩ := Finset.mem_image.mp ha
        have := Finset.card_le_univ (Finset.univ.filter (fun x : ZMod n => χ x = r))
        simpa [freq, ZMod.card] using this
      let f : BigType := fun j =>
        if hj : j.1 < B.card then
          let r := (eB.symm ⟨j.1, hj⟩).1
          some (r, ⟨a r, Nat.lt_succ_of_le (ha_le r)⟩)
        else none
      refine ⟨f, fun r => ⟨fun hr => ?_, fun j v hjv => ?_⟩⟩
      · have hrB : r ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
        set idx := eB ⟨r, hrB⟩
        refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hBK⟩, ?_⟩
        simp only [f, idx.2, ↓reduceDIte]
        have hback : (eB.symm ⟨idx.1, idx.2⟩).1 = r := by
          have : (⟨idx.1, idx.2⟩ : Fin B.card) = idx := Fin.ext rfl
          rw [this, Equiv.symm_apply_apply]
        simp [hback]
      · simp only [f] at hjv
        split_ifs at hjv with hj
        simp only [Option.some.injEq, Prod.mk.injEq] at hjv
        obtain ⟨hr_eq, hv_eq⟩ := hjv
        refine ⟨?_, by rw [← hv_eq, hr_eq]⟩
        rw [← hr_eq]
        exact (Finset.mem_filter.mp (eB.symm ⟨j.1, hj⟩).2).2
    let eN : Fin n ≃ ZMod n :=
      { toFun := fun i => (i.1 : ZMod n)
        invFun := fun r => ⟨r.val, ZMod.val_lt r⟩
        left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.2)
        right_inv := fun r => ZMod.natCast_zmod_val r }
    let aSmall (a : ZMod n → ℕ) (i : Fin n) : ℕ :=
      if isBig a (eN i) then 0 else a (eN i)
    have hSmall_sum : ∀ a ∈ S, ∑ i : Fin n, aSmall a i ≤ T := by
      intro a ha
      have h2 := (hprop a ha).2
      have hbi : ∑ i : Fin n, aSmall a i =
          ∑ r ∈ Finset.univ.filter (fun r => ¬ isBig a r), a r := by
        rw [Finset.sum_filter]
        refine (Finset.sum_congr rfl fun i _ => by simp only [aSmall, ite_not]).trans
          (Equiv.sum_comp eN (fun r : ZMod n => if ¬ isBig a r then a r else 0))
      exact hbi.le.trans h2
    let bar (a : ZMod n → ℕ) (i : Fin n) : ℕ :=
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), aSmall a j) + i.1
    have hbar_strict : ∀ a : ZMod n → ℕ, StrictMono (bar a) := by
      intro a i₁ i₂ hlt
      dsimp only [bar]
      have hsub : Finset.univ.filter (fun j : Fin n => j ≤ i₁) ⊆
          Finset.univ.filter (fun j : Fin n => j ≤ i₂) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hj.2.trans hlt.le⟩
      have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i₁), aSmall a j ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i₂), aSmall a j :=
        Finset.sum_le_sum_of_subset hsub
      have hi : i₁.1 < i₂.1 := hlt
      omega
    have hbar_lt : ∀ a ∈ S, ∀ i : Fin n, bar a i < n + T := by
      intro a ha i
      dsimp only [bar]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), aSmall a j ≤
          ∑ j : Fin n, aSmall a j :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h2 := hSmall_sum a ha
      have h3 : i.1 < n := i.2
      omega
    let barFin (a : ZMod n → ℕ) (ha : a ∈ S) (i : Fin n) : Fin (n + T) :=
      ⟨bar a i, hbar_lt a ha i⟩
    let enc (a : ZMod n → ℕ) (ha : a ∈ S) : BigType × Finset (Fin (n + T)) :=
      (Classical.choose (hBig_ex a ha), Finset.univ.image (barFin a ha))
    have henc_mem : ∀ a (ha : a ∈ S), enc a ha ∈ (Finset.univ : Finset BigType) ×ˢ SmallSet := by
      intro a ha
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
      rw [Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ h
        exact (hbar_strict a).injective (congr_arg Fin.val h)
    have hstrict_eq_of_image : ∀ (g₁ g₂ : Fin n → Fin (n + T)),
        StrictMono g₁ → StrictMono g₂ →
        Finset.univ.image g₁ = Finset.univ.image g₂ → g₁ = g₂ := by
      intro g₁ g₂ h₁ h₂ himg
      have hrank : ∀ (g : Fin n → Fin (n + T)), StrictMono g → ∀ i : Fin n,
          ((Finset.univ.image g).filter (fun x => x < g i)).card = i.1 := by
        intro g hg i
        have hbij : ((Finset.univ.image g).filter (fun x => x < g i)).card =
            (Finset.univ.filter (fun j : Fin n => j < i)).card := by
          refine Finset.card_bij (fun x _ => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1))
            ?_ ?_ ?_
          · intro x hx
            have hx_img := (Finset.mem_filter.mp hx).1
            have hx_lt := (Finset.mem_filter.mp hx).2
            have hj := (Classical.choose_spec (Finset.mem_image.mp hx_img)).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hge
            push Not at hge
            have := hg.monotone hge
            rw [hj] at this
            exact not_lt_of_ge this hx_lt
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hx₁).1)).2
            have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hx₂).1)).2
            rw [← h1, ← h2, heq]
          · intro j hj
            have hj_lt : j < i := (Finset.mem_filter.mp hj).2
            refine ⟨g j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hg hj_lt⟩, ?_⟩
            have hspec := (Classical.choose_spec (Finset.mem_image.mp
              (Finset.mem_image_of_mem g (Finset.mem_univ j)))).2
            exact hg.injective hspec
        rw [hbij]
        have hlt_card : (Finset.univ.filter (fun j : Fin n => j < i)).card = i.1 := by
          refine (Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_).trans (Finset.card_range i.1)
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro m hm
            have hm' : m < i.1 := Finset.mem_range.mp hm
            exact ⟨⟨m, lt_trans hm' i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        exact hlt_card
      funext i
      by_contra hne
      have hcard_lt : ∀ x y : Fin (n + T), x ∈ Finset.univ.image g₁ → x < y →
          ((Finset.univ.image g₁).filter (fun z => z < x)).card <
            ((Finset.univ.image g₁).filter (fun z => z < y)).card := by
        intro x y hx hxy
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hz.2.trans hxy⟩
        · intro heq
          have hx_in : x ∈ (Finset.univ.image g₁).filter (fun z => z < y) :=
            Finset.mem_filter.mpr ⟨hx, hxy⟩
          rw [← heq] at hx_in
          exact lt_irrefl x (Finset.mem_filter.mp hx_in).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc := hcard_lt (g₁ i) (g₂ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hlt
        rw [hrank g₁ h₁ i, himg, hrank g₂ h₂ i] at hc
        exact lt_irrefl _ hc
      · have hc := hcard_lt (g₂ i) (g₁ i) (by rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hgt
        rw [hrank g₁ h₁ i, himg, hrank g₂ h₂ i] at hc
        exact lt_irrefl _ hc
    have henc_inj : ∀ a₁ (ha₁ : a₁ ∈ S) a₂ (ha₂ : a₂ ∈ S), enc a₁ ha₁ = enc a₂ ha₂ → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ heq
      have hbig_eq : Classical.choose (hBig_ex a₁ ha₁) = Classical.choose (hBig_ex a₂ ha₂) :=
        congr_arg Prod.fst heq
      have hbar_img_eq : Finset.univ.image (barFin a₁ ha₁) = Finset.univ.image (barFin a₂ ha₂) :=
        congr_arg Prod.snd heq
      have hbarFin_eq : barFin a₁ ha₁ = barFin a₂ ha₂ :=
        hstrict_eq_of_image _ _ (fun _ _ h => hbar_strict a₁ h) (fun _ _ h => hbar_strict a₂ h) hbar_img_eq
      have hbar_eq : ∀ i : Fin n, bar a₁ i = bar a₂ i := fun i =>
        congr_arg Fin.val (congr_fun hbarFin_eq i)
      have hSmall_eq : ∀ i : Fin n, aSmall a₁ i = aSmall a₂ i := by
        intro i
        have hsum_eq : ∀ k : Fin n,
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), aSmall a₁ j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), aSmall a₂ j := by
          intro k
          have := hbar_eq k
          dsimp only [bar] at this
          omega
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, NeZero.pos n⟩ := Fin.ext hi0
          have hset : Finset.univ.filter (fun j : Fin n => j ≤ i) = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hle; exact Fin.ext (Nat.eq_zero_of_le_zero (by rw [← hi0]; exact hle) |>.trans hi0.symm)
            · intro h; rw [h]
          have hs := hsum_eq i
          rw [hset, Finset.sum_singleton, Finset.sum_singleton] at hs
          exact hs
        · set ip : Fin n := ⟨i.1 - 1, by omega⟩
          have hset : Finset.univ.filter (fun j : Fin n => j ≤ i) =
              insert i (Finset.univ.filter (fun j : Fin n => j ≤ ip)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hle
              by_cases hj : j = i
              · left; exact hj
              · right
                have hlt : j.1 < i.1 := lt_of_le_of_ne hle (fun h => hj (Fin.ext h))
                change j.1 ≤ i.1 - 1; omega
            · rintro (rfl | hle)
              · exact le_rfl
              · exact le_trans hle (show ip.1 ≤ i.1 by dsimp [ip]; omega)
          have hnot : i ∉ Finset.univ.filter (fun j : Fin n => j ≤ ip) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ip, Fin.le_def]
            omega
          have hs1 := hsum_eq i
          have hs2 := hsum_eq ip
          rw [hset, Finset.sum_insert hnot, Finset.sum_insert hnot] at hs1
          omega
      have hspec₁ := Classical.choose_spec (hBig_ex a₁ ha₁)
      have hspec₂ := Classical.choose_spec (hBig_ex a₂ ha₂)
      funext r
      by_cases hbig₁ : isBig a₁ r
      · obtain ⟨j, hj⟩ := (hspec₁ r).1 hbig₁
        rw [hbig_eq] at hj
        have ⟨_, hval₂⟩ := (hspec₂ r).2 j _ hj
        exact hval₂.symm
      · by_cases hbig₂ : isBig a₂ r
        · obtain ⟨j, hj⟩ := (hspec₂ r).1 hbig₂
          rw [← hbig_eq] at hj
          exact absurd ((hspec₁ r).2 j _ hj).1 hbig₁
        · have hi := hSmall_eq (eN.symm r)
          simp only [aSmall, Equiv.apply_symm_apply, hbig₁, hbig₂, ↓reduceIte] at hi
          exact hi
    have hcard_le : S.card ≤ ((Finset.univ : Finset BigType) ×ˢ SmallSet).card := by
      refine Finset.card_le_card_of_injOn
        (fun a => if ha : a ∈ S then enc a ha else (fun _ => none, ∅)) ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe] at ha ⊢
        rw [dif_pos ha]
        exact henc_mem a ha
      · intro a₁ ha₁ a₂ ha₂ h
        simp only [Finset.mem_coe] at ha₁ ha₂
        dsimp only at h
        rw [dif_pos ha₁, dif_pos ha₂] at h
        exact henc_inj a₁ ha₁ a₂ ha₂ h
    rw [Finset.card_product, Finset.card_univ] at hcard_le
    exact hcard_le
  -- Bound Fintype.card BigType ≤ (n + 1)^(2 * K) and SmallSet.card ≤ exp((η / 2) * n)
  have hBig_card : (Fintype.card BigType : ℝ) ≤ ((n + 1 : ℝ) ^ (2 * K)) := by
    have hnat : Fintype.card BigType = (n * (n + 1) + 1) ^ K := by
      simp [BigType, Fintype.card_pi, Fintype.card_option, Fintype.card_prod, ZMod.card]
    have hle : n * (n + 1) + 1 ≤ (n + 1) ^ 2 := by nlinarith
    have hpow : (n * (n + 1) + 1) ^ K ≤ ((n + 1) ^ 2) ^ K := Nat.pow_le_pow_left hle K
    rw [← pow_mul] at hpow
    rw [hnat]
    exact_mod_cast hpow
  have hSmall_card : (SmallSet.card : ℝ) ≤ Real.exp ((η / 2) * n) := by
    have hsc : SmallSet.card = (n + T).choose T := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_symm_add
    rw [hsc]
    by_cases hT0 : T = 0
    · rw [hT0, Nat.choose_zero_right, Nat.cast_one]
      exact Real.one_le_exp (by positivity)
    · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
      have h1 := choose_le_exp_pow (n + T) T hT1 (Nat.le_add_left T n)
      have hT_le_δn : (T : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
      have hnT_le : ((n + T : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        push_cast; nlinarith
      have hbase_le : Real.exp 1 * ((n + T : ℕ) : ℝ) / (T : ℝ) ≤ Real.exp 1 * (2 * (n : ℝ)) / (T : ℝ) := by
        gcongr
      have hpow_le : (Real.exp 1 * ((n + T : ℕ) : ℝ) / (T : ℝ)) ^ T ≤
          (Real.exp 1 * (2 * (n : ℝ)) / (T : ℝ)) ^ T :=
        pow_le_pow_left₀ (by positivity) hbase_le T
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
      have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have hδn_le_2n : δ * (n : ℝ) ≤ 2 * (n : ℝ) := by nlinarith
      have hlog_mono := x_mul_log_div_mono hT_pos hT_le_δn hδn_le_2n
      have hsimp : Real.exp 1 * (2 * (n : ℝ)) / (δ * (n : ℝ)) = 2 * Real.exp 1 / δ := by
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn_ne, hδ_pos.ne']
      rw [hsimp] at hlog_mono
      have hlog_bound : (T : ℝ) * Real.log (Real.exp 1 * (2 * (n : ℝ)) / (T : ℝ)) ≤ (η / 2) * (n : ℝ) := by
        calc (T : ℝ) * Real.log (Real.exp 1 * (2 * (n : ℝ)) / (T : ℝ))
            ≤ δ * (n : ℝ) * Real.log (2 * Real.exp 1 / δ) := hlog_mono
          _ = (δ * Real.log (2 * Real.exp 1 / δ)) * (n : ℝ) := by ring
          _ ≤ (η / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ_ent (Nat.cast_nonneg n)
      calc (((n + T).choose T : ℕ) : ℝ)
          ≤ (Real.exp 1 * ((n + T : ℕ) : ℝ) / (T : ℝ)) ^ T := h1
        _ ≤ (Real.exp 1 * (2 * (n : ℝ)) / (T : ℝ)) ^ T := hpow_le
        _ = Real.exp ((T : ℝ) * Real.log (Real.exp 1 * (2 * (n : ℝ)) / (T : ℝ))) := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
        _ ≤ Real.exp ((η / 2) * (n : ℝ)) := Real.exp_le_exp.mpr hlog_bound
  calc (S.card : ℝ)
      ≤ (Fintype.card BigType : ℝ) * (SmallSet.card : ℝ) := by exact_mod_cast hS_card
    _ ≤ ((n + 1 : ℝ) ^ (2 * K)) * Real.exp ((η / 2) * n) :=
        mul_le_mul hBig_card hSmall_card (Nat.cast_nonneg _) (by positivity)
    _ ≤ Real.exp ((η / 2) * n) * Real.exp ((η / 2) * n) :=
        mul_le_mul_of_nonneg_right hpoly_n (Real.exp_pos _).le
    _ = Real.exp (η * n) := by rw [← Real.exp_add]; congr 1; ring

lemma card_le_orbit_bound (n : ℕ) [NeZero n] (H η : ℝ) (hH : H ≤ 10)
    (horbits : ((Finset.univ.filter (fun χ : ZMod n → ZMod n =>
      (orbitCard n χ : ℝ) ≤ Real.exp (10 * n))).image (fun χ => freq χ)).card ≤ Real.exp (η * n)) :
    ((Finset.univ.filter (fun χ : ZMod n → ZMod n =>
      (orbitCard n χ : ℝ) ≤ Real.exp (H * n))).card : ℝ) ≤ Real.exp ((H + η) * n) := by
  set A := Finset.univ.filter (fun χ : ZMod n → ZMod n => (orbitCard n χ : ℝ) ≤ Real.exp (H * n))
  set S := (Finset.univ.filter (fun χ : ZMod n → ZMod n => (orbitCard n χ : ℝ) ≤ Real.exp (10 * n))).image
    (fun χ => freq χ)
  have hmaps : ∀ χ ∈ A, freq χ ∈ S := by
    intro χ hχ
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    exact (Finset.mem_filter.mp hχ).2.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hfib_le : ∀ a ∈ S, ((A.filter (fun χ => freq χ = a)).card : ℝ) ≤ Real.exp (H * n) := by
    intro a _
    by_cases hne : (A.filter (fun χ => freq χ = a)).Nonempty
    · obtain ⟨χ₀, hχ₀⟩ := hne
      have hχ₀A : χ₀ ∈ A := (Finset.mem_filter.mp hχ₀).1
      have hχ₀a : freq χ₀ = a := (Finset.mem_filter.mp hχ₀).2
      have hsub : A.filter (fun χ => freq χ = a) ⊆
          Finset.univ.image (fun σ : Equiv.Perm (ZMod n) => χ₀ ∘ σ) := by
        intro χ hχ
        have hfreq_eq : freq χ = freq χ₀ := ((Finset.mem_filter.mp hχ).2).trans hχ₀a.symm
        -- Construct σ : Perm (ZMod n) with χ = χ₀ ∘ σ by matching fibers of each value r
        have hfib_bij : ∀ r : ZMod n,
            Nonempty ({x : ZMod n // χ x = r} ≃ {y : ZMod n // χ₀ y = r}) := by
          intro r
          apply Fintype.card_eq.mp
          rw [Fintype.card_subtype, Fintype.card_subtype]
          exact congr_fun hfreq_eq r
        let g (r : ZMod n) : {x : ZMod n // χ x = r} ≃ {y : ZMod n // χ₀ y = r} :=
          Classical.choice (hfib_bij r)
        have hfwd_eq : ∀ (r₁ r₂ : ZMod n) (hr : r₁ = r₂) (x : ZMod n)
            (hx₁ : χ x = r₁) (hx₂ : χ x = r₂), (g r₁ ⟨x, hx₁⟩).1 = (g r₂ ⟨x, hx₂⟩).1 := by
          intro _ _ hr _ _ _; subst hr; rfl
        have hinv_eq : ∀ (r₁ r₂ : ZMod n) (hr : r₁ = r₂) (y : ZMod n)
            (hy₁ : χ₀ y = r₁) (hy₂ : χ₀ y = r₂), ((g r₁).symm ⟨y, hy₁⟩).1 = ((g r₂).symm ⟨y, hy₂⟩).1 := by
          intro _ _ hr _ _ _; subst hr; rfl
        let σ : Equiv.Perm (ZMod n) :=
          { toFun := fun x => (g (χ x) ⟨x, rfl⟩).1
            invFun := fun y => ((g (χ₀ y)).symm ⟨y, rfl⟩).1
            left_inv := fun x => by
              dsimp only; set y := (g (χ x) ⟨x, rfl⟩).1; have hy : χ₀ y = χ x := (g (χ x) ⟨x, rfl⟩).2
              rw [hinv_eq (χ₀ y) (χ x) hy y rfl hy]
              exact congr_arg Subtype.val ((g (χ x)).symm_apply_apply ⟨x, rfl⟩)
            right_inv := fun y => by
              dsimp only; set x := ((g (χ₀ y)).symm ⟨y, rfl⟩).1; have hx : χ x = χ₀ y := ((g (χ₀ y)).symm ⟨y, rfl⟩).2
              rw [hfwd_eq (χ x) (χ₀ y) hx x rfl hx]
              exact congr_arg Subtype.val ((g (χ₀ y)).apply_symm_apply ⟨y, rfl⟩) }
        refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, ?_⟩
        ext x
        exact (g (χ x) ⟨x, rfl⟩).2
      have hcard : (A.filter (fun χ => freq χ = a)).card ≤ orbitCard n χ₀ :=
        Finset.card_le_card hsub
      exact (Nat.cast_le.mpr hcard).trans (Finset.mem_filter.mp hχ₀A).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact (Real.exp_pos _).le
  have hsum := Finset.card_eq_sum_card_fiberwise (f := freq) (s := A) (t := S) hmaps
  rw [hsum, Nat.cast_sum]
  calc ∑ a ∈ S, ((A.filter (fun χ => freq χ = a)).card : ℝ)
      ≤ ∑ _a ∈ S, Real.exp (H * n) := Finset.sum_le_sum hfib_le
    _ = (S.card : ℝ) * Real.exp (H * n) := by simp
    _ ≤ Real.exp (η * n) * Real.exp (H * n) :=
        mul_le_mul_of_nonneg_right horbits (Real.exp_pos _).le
    _ = Real.exp ((H + η) * n) := by rw [← Real.exp_add]; congr 1; ring

lemma medium_entropy_sum_eventually :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∑ χ ∈ Finset.univ.filter (fun χ : ZMod n → ZMod n =>
        Real.exp ((1 / 20000 : ℝ) * n) ≤ (orbitCard n χ : ℝ) ∧
        (orbitCard n χ : ℝ) < Real.exp (10 * n)), ‖F n χ‖ ^ 3 ≤
      150 * Real.exp (-(3 / 400000 : ℝ) * n) := by
  obtain ⟨N₁, hN₁⟩ := srh_error_eventually (1 / 300000 : ℝ) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := num_orbits_le_exp (1 / 200000 : ℝ) (by norm_num)
  refine ⟨max N₁ N₂, fun n _ hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  let H_val (j : ℕ) : ℝ := 10 * (9 / 10 : ℝ) ^ j
  set Med := Finset.univ.filter (fun χ : ZMod n → ZMod n =>
    Real.exp ((1 / 20000 : ℝ) * n) ≤ (orbitCard n χ : ℝ) ∧
    (orbitCard n χ : ℝ) < Real.exp (10 * n))
  let Slice (j : ℕ) : Finset (ZMod n → ZMod n) :=
    Med.filter (fun χ : ZMod n → ZMod n =>
      Real.exp ((9 / 10 : ℝ) * H_val j * n) ≤ (orbitCard n χ : ℝ) ∧
      (orbitCard n χ : ℝ) ≤ Real.exp (H_val j * n))
  have hH150 : H_val 150 ≤ 1 / 20000 := by
    dsimp only [H_val]
    have hpow : (9 / 10 : ℝ) ^ 150 ≤ (1 / 200000 : ℝ) := by norm_num
    linarith
  have hcover : Med ⊆ (Finset.range 150).biUnion Slice := by
    intro χ hχ
    obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hχ).2
    have h0 : (orbitCard n χ : ℝ) ≤ Real.exp (H_val 0 * n) := by
      dsimp only [H_val]; simpa using hhi.le
    have hex : ∃ j < 150, Real.exp (H_val (j + 1) * n) ≤ (orbitCard n χ : ℝ) ∧
        (orbitCard n χ : ℝ) ≤ Real.exp (H_val j * n) := by
      by_contra hno
      push Not at hno
      have hall : ∀ j ≤ 150, (orbitCard n χ : ℝ) < Real.exp (H_val j * n) := by
        intro j
        induction j with
        | zero => intro _; dsimp only [H_val]; simpa using hhi
        | succ m ih =>
          intro hm
          have hm150 : m < 150 := by omega
          by_contra hge
          push Not at hge
          have hbad := hno m hm150 hge
          exact not_lt_of_gt (ih (by omega)) hbad
      have hle_exp : Real.exp (H_val 150 * n) ≤ Real.exp ((1 / 20000 : ℝ) * n) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hH150 (Nat.cast_nonneg n))
      have hstrict := hall 150 le_rfl
      exact not_lt_of_ge (hle_exp.trans hlo) hstrict
    obtain ⟨j, hj, hlo_j, hhi_j⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hχ, ?_, hhi_j⟩⟩
    have hstep : (9 / 10 : ℝ) * H_val j = H_val (j + 1) := by
      dsimp only [H_val]; rw [pow_succ]; ring
    rw [hstep]
    exact hlo_j
  have hslice_bound : ∀ j ∈ Finset.range 150,
      ∑ χ ∈ Slice j, ‖F n χ‖ ^ 3 ≤ Real.exp (-(3 / 400000 : ℝ) * n) := by
    intro j _
    by_cases hne : (Slice j).Nonempty
    · obtain ⟨χ₀, hχ₀⟩ := hne
      have hχ₀Med := (Finset.mem_filter.mp hχ₀).1
      have hχ₀lo := (Finset.mem_filter.mp hχ₀Med).2.1
      have hχ₀hi := (Finset.mem_filter.mp hχ₀).2.2
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have hH_ge : (1 / 20000 : ℝ) ≤ H_val j := by
        have hle := Real.exp_le_exp.mp (hχ₀lo.trans hχ₀hi)
        exact le_of_mul_le_mul_right hle hn_pos
      have hH_le10 : H_val j ≤ 10 := by
        dsimp only [H_val]
        have : (9 / 10 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hcard_slice : ((Slice j).card : ℝ) ≤ Real.exp ((H_val j + 1 / 200000) * n) := by
        have hsub : Slice j ⊆ Finset.univ.filter (fun χ : ZMod n → ZMod n =>
            (orbitCard n χ : ℝ) ≤ Real.exp (H_val j * n)) := by
          intro χ hχ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hχ).2.2⟩
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
          (card_le_orbit_bound n (H_val j) (1 / 200000) hH_le10 h2)
      have hpt : ∀ χ ∈ Slice j, ‖F n χ‖ ^ 3 ≤
          Real.exp ((1 / 200000 - (27 / 20 : ℝ) * H_val j) * n) := by
        intro χ hχ
        have hχMed := (Finset.mem_filter.mp hχ).1
        have hχ_orb_lt10 : (orbitCard n χ : ℝ) ≤ Real.exp (10 * n) :=
          (Finset.mem_filter.mp hχMed).2.2.le
        have hχ_lo : Real.exp ((9 / 10 : ℝ) * H_val j * n) ≤ (orbitCard n χ : ℝ) :=
          (Finset.mem_filter.mp hχ).2.1
        have hsrh := srh_finite_sum_bound n χ
        have herr := h1 χ hχ_orb_lt10
        have hsq : ‖F n χ‖ ^ 2 ≤ Real.exp ((1 / 300000 - (9 / 10 : ℝ) * H_val j) * n) := by
          have hmul : Real.exp ((9 / 10 : ℝ) * H_val j * n) * ‖F n χ‖ ^ 2 ≤
              Real.exp ((1 / 300000 : ℝ) * n) :=
            (mul_le_mul_of_nonneg_right hχ_lo (sq_nonneg _)).trans
              (by rw [mul_comm]; exact hsrh.trans herr)
          calc ‖F n χ‖ ^ 2
              ≤ Real.exp ((1 / 300000 : ℝ) * n) / Real.exp ((9 / 10 : ℝ) * H_val j * n) :=
                (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)
            _ = Real.exp ((1 / 300000 - (9 / 10 : ℝ) * H_val j) * n) := by
                rw [← Real.exp_sub]; congr 1; ring
        have hcube_sq : (‖F n χ‖ ^ 3) ^ 2 ≤
            (Real.exp ((1 / 200000 - (27 / 20 : ℝ) * H_val j) * n)) ^ 2 := by
          calc (‖F n χ‖ ^ 3) ^ 2 = (‖F n χ‖ ^ 2) ^ 3 := by ring
            _ ≤ (Real.exp ((1 / 300000 - (9 / 10 : ℝ) * H_val j) * n)) ^ 3 :=
                pow_le_pow_left₀ (sq_nonneg _) hsq 3
            _ = (Real.exp ((1 / 200000 - (27 / 20 : ℝ) * H_val j) * n)) ^ 2 := by
                rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
                congr 1; push_cast; ring
        nlinarith [pow_nonneg (norm_nonneg (F n χ)) 3,
          Real.exp_pos ((1 / 200000 - (27 / 20 : ℝ) * H_val j) * n)]
      calc ∑ χ ∈ Slice j, ‖F n χ‖ ^ 3
          ≤ ∑ _χ ∈ Slice j, Real.exp ((1 / 200000 - (27 / 20 : ℝ) * H_val j) * n) :=
            Finset.sum_le_sum hpt
        _ = ((Slice j).card : ℝ) * Real.exp ((1 / 200000 - (27 / 20 : ℝ) * H_val j) * n) := by simp
        _ ≤ Real.exp ((H_val j + 1 / 200000) * n) *
            Real.exp ((1 / 200000 - (27 / 20 : ℝ) * H_val j) * n) :=
            mul_le_mul_of_nonneg_right hcard_slice (Real.exp_pos _).le
        _ = Real.exp ((1 / 100000 - (7 / 20 : ℝ) * H_val j) * n) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(3 / 400000 : ℝ) * n) := by
            apply Real.exp_le_exp.mpr
            nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact (Real.exp_pos _).le
  have hbiUnion_le : ∀ s : Finset ℕ,
      ∑ χ ∈ s.biUnion Slice, ‖F n χ‖ ^ 3 ≤ ∑ j ∈ s, ∑ χ ∈ Slice j, ‖F n χ‖ ^ 3 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert has]
      have hu := Finset.sum_union_inter (s₁ := Slice a) (s₂ := s.biUnion Slice)
        (f := fun χ => ‖F n χ‖ ^ 3)
      have hi : 0 ≤ ∑ χ ∈ Slice a ∩ s.biUnion Slice, ‖F n χ‖ ^ 3 :=
        Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 3
      linarith
  calc ∑ χ ∈ Med, ‖F n χ‖ ^ 3
      ≤ ∑ χ ∈ (Finset.range 150).biUnion Slice, ‖F n χ‖ ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => pow_nonneg (norm_nonneg _) 3)
    _ ≤ ∑ j ∈ Finset.range 150, ∑ χ ∈ Slice j, ‖F n χ‖ ^ 3 := hbiUnion_le (Finset.range 150)
    _ ≤ ∑ _j ∈ Finset.range 150, Real.exp (-(3 / 400000 : ℝ) * n) :=
        Finset.sum_le_sum hslice_bound
    _ = 150 * Real.exp (-(3 / 400000 : ℝ) * n) := by simp

end Mod2

end EMM

/- Geometric bounds from the nonzero-frequency merger recurrence. -/

namespace CyclicCompleteMapping

open Finset
open scoped BigOperators Classical

noncomputable def sparseWeight (n m : ℕ) : ℝ :=
  Real.sqrt ((n.descFactorial m : ℝ) * (m.factorial : ℝ))

lemma sparseWeight_nonneg (n m : ℕ) : 0 ≤ sparseWeight n m :=
  Real.sqrt_nonneg _

lemma sparseWeight_succ (n m : ℕ) :
    sparseWeight n (m + 1) =
      Real.sqrt (((n - m : ℕ) : ℝ) * (m + 1 : ℕ)) * sparseWeight n m := by
  unfold sparseWeight
  rw [← Real.sqrt_mul (by positivity), Nat.descFactorial_succ, Nat.factorial_succ]
  push_cast
  congr 1
  ring

private lemma sparseWeight_oneStep (n k : ℕ) (hn : 100 * (k + 3) ≤ n) :
    (k + 2 : ℕ) * sparseWeight n (k + 2) ≤ (1 / 9 : ℝ) * sparseWeight n (k + 3) := by
  rw [show k + 3 = (k + 2) + 1 by omega, sparseWeight_succ n (k + 2)]
  let v : ℝ := (k + 2 : ℕ)
  let u : ℝ := (n - (k + 2) : ℕ)
  have hu : 81 * v ≤ u := by
    dsimp [u, v]
    exact_mod_cast (show 81 * (k + 2) ≤ n - (k + 2) by omega)
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hw : v ≤ ((k + 2 + 1 : ℕ) : ℝ) := by
    dsimp [v]
    exact_mod_cast Nat.le_succ (k + 2)
  have hr : 9 * v ≤ Real.sqrt (u * ((k + 2 + 1 : ℕ) : ℝ)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    calc (9 * v)^2 = (81 * v) * v := by ring
      _ ≤ u * ((k + 2 + 1 : ℕ) : ℝ) :=
        mul_le_mul hu hw hv (by dsimp [u]; positivity)
  have hs : v ≤ (1 / 9 : ℝ) * Real.sqrt (u * ((k + 2 + 1 : ℕ) : ℝ)) := by linarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hs (sparseWeight_nonneg n (k + 2))

private lemma sparseWeight_twoStep (n k : ℕ) (hn : 100 * (k + 3) ≤ n) :
    ((k + 3 : ℕ) / 2 : ℝ) * (n - (k + 1) : ℕ) * sparseWeight n (k + 1) ≤
      (2 / 3 : ℝ) * sparseWeight n (k + 3) := by
  let m : ℝ := (k + 3 : ℕ)
  let j : ℝ := (k + 2 : ℕ)
  let u : ℝ := (n - (k + 2) : ℕ)
  let v : ℝ := (n - (k + 1) : ℕ)
  have hj : m ≤ (3 / 2) * j := by dsimp [m, j]; push_cast; linarith
  have h₁ : (10 : ℝ) ≤ u := by
    dsimp [u]
    exact_mod_cast (show 10 ≤ n - (k + 2) by omega)
  have hu : v = u + 1 := by
    dsimp [u, v]
    exact_mod_cast (show n - (k + 1) = n - (k + 2) + 1 by omega)
  have hv : v ≤ (10 / 9) * u := by linarith
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hj0 : 0 ≤ j := Nat.cast_nonneg _
  have hv0 : 0 ≤ v := Nat.cast_nonneg _
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  have hmul : 9 * (m * v) ≤ 16 * (u * j) := by
    have h := mul_le_mul hj hv hv0 (mul_nonneg (by norm_num) hj0)
    have hpos := mul_nonneg hu0 hj0
    linarith
  have hsq : (3 / 4 * (m * v)) ^ 2 ≤ (u * m) * (v * j) := by
    calc (3 / 4 * (m * v)) ^ 2 = (m * v) * (9 * (m * v)) / 16 := by ring
      _ ≤ (m * v) * (16 * (u * j)) / 16 := by gcongr
      _ = _ := by ring
  have hres : 3 / 4 * (m * v) ≤ Real.sqrt (u * m) * Real.sqrt (v * j) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
  have hres' : m / 2 * v ≤ (2 / 3) * (Real.sqrt (u * m) * Real.sqrt (v * j)) := by linarith
  have hs₂ := sparseWeight_succ n (k + 2)
  have hs₁ := sparseWeight_succ n (k + 1)
  rw [show k + 2 + 1 = k + 3 by omega] at hs₂
  rw [show k + 1 + 1 = k + 2 by omega] at hs₁
  rw [hs₂, hs₁]
  simpa only [mul_assoc, m, j, u, v] using
    mul_le_mul_of_nonneg_right hres' (sparseWeight_nonneg n (k + 1))

private lemma swapHead {m : ℕ} {A : Type*} (χ : Fin (m + 1) → A) (i : Fin (m + 1)) :
    χ ∘ Equiv.swap 0 i = Fin.cons (χ i) (Fin.tail (χ ∘ Equiv.swap 0 i)) := by
  rw [← Fin.cons_self_tail (χ ∘ Equiv.swap 0 i)]
  simp

private lemma sparseSum_norm_two_bound {n : ℕ} [NeZero n] (hn : 200 ≤ n)
    (χ : Fin 2 → ZMod n) (hχ : ∀ i, χ i ≠ 0) :
    ‖sparseSum χ‖ ≤ (9 / 10 : ℝ)^2 * sparseWeight n 2 := by
  have hχ' : χ = Fin.cons (χ 0) (Fin.cons (Fin.tail χ 0) (Fin.tail (Fin.tail χ))) := by
    rw [Fin.cons_self_tail, Fin.cons_self_tail]
  have hnorm : ‖sparseSum χ‖ ≤ (n : ℝ) := by
    rw [hχ', sparseSum_two (hχ 0)]
    split <;> simp [Nat.cast_nonneg]
  refine hnorm.trans ?_
  unfold sparseWeight
  rw [show (9 / 10 : ℝ)^2 = 81 / 100 by norm_num, ← div_le_iff₀' (by norm_num : (0:ℝ) < 81/100)]
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
  have h : (199 / 200 : ℝ) * n ≤ (n - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    have hn' : (200 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hh := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)
  nlinarith

/-- A geometric pointwise bound for coefficients of small nonzero support.
This is the scalar form of the merger argument in Eberhard–Manners–Mrazović, §5. -/
theorem sparseSum_norm_small {n : ℕ} [NeZero n] (hn : Odd n) (m : ℕ)
    (hm : 100 * m ≤ n) (χ : Fin m → ZMod n) (hχ : ∀ i, χ i ≠ 0) :
    ‖sparseSum χ‖ ≤ (9 / 10 : ℝ)^m * sparseWeight n m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain _ | _ | _ | k := m
    · simp [sparseSum_empty, sparseWeight]
    · rw [← Fin.cons_self_tail χ, sparseSum_cons (hχ 0)]
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, norm_zero] using
        (mul_nonneg (by positivity : 0 ≤ (9 / 10 : ℝ)^1) (sparseWeight_nonneg n 1))
    · exact sparseSum_norm_two_bound (by omega) χ hχ
    · have hk : 100 * (k + 3) ≤ n := hm
      obtain ⟨i, hi⟩ := exists_opposite_count_le_half χ (fun i ↦ zmod_ne_neg_of_odd hn (hχ i))
      let τ : Equiv.Perm (Fin (k + 3)) := Equiv.swap 0 i
      let r := χ i
      let w : Fin (k + 2) → ZMod n := Fin.tail (χ ∘ τ)
      let v (j : Fin (k + 2)) := Function.update w j (w j + r)
      let B : Finset (Fin (k + 2)) := univ.filter (fun j ↦ w j + r = 0)
      let A : Finset (Fin (k + 2)) := univ.filter (fun j ↦ w j + r ≠ 0)
      have hunzero (j : Fin (k + 2)) : w j ≠ 0 := hχ _
      have hmerge : sparseSum χ = -∑ j, sparseSum (v j) := by
        rw [← sparseSum_reindex χ τ, show χ ∘ τ = Fin.cons r w from swapHead χ i,
          sparseSum_cons (hχ i)]
      have hbcard : 2 * B.card ≤ k + 3 := by
        have hle : B.card ≤ (univ.filter (fun j ↦ χ j = -χ i)).card :=
          Finset.card_le_card_of_injOn
          (fun j : Fin (k + 2) ↦ τ j.succ)
          (s := B) (t := univ.filter (fun j ↦ χ j = -χ i))
          (by
            intro j hj
            have he : w j + r = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_univ _, eq_neg_of_add_eq_zero_left he⟩))
          (τ.injective.comp (Fin.succ_injective _)).injOn
        rw [Fintype.card_fin] at hi
        have he :
            (univ.filter (fun j : Fin (k + 3) ↦ χ j = -χ i)) =
              @Finset.filter (Fin (k + 3)) (fun j ↦ χ j = -χ i)
                (fun j ↦ Classical.propDecidable _) univ := by
          ext j
          simp
        rw [he] at hle
        exact ((Nat.mul_le_mul_left 2 hle).trans hi).trans (show k + 1 + 1 + 1 ≤ k + 3 by omega)
      have hnA (j : Fin (k + 2)) (hj : j ∈ A) :
          ‖sparseSum (v j)‖ ≤ (9 / 10 : ℝ)^(k + 2) * sparseWeight n (k + 2) := by
        apply ih (k + 2) (by omega) (by omega)
        intro l
        by_cases he : l = j
        · simpa only [v, he, Function.update_self] using (mem_filter.mp hj).2
        · simpa only [v, Function.update_of_ne he] using hunzero l
      have hnB (j : Fin (k + 2)) (hj : j ∈ B) :
          ‖sparseSum (v j)‖ ≤ (n - (k + 1) : ℕ) *
            ((9 / 10 : ℝ)^(k + 1) * sparseWeight n (k + 1)) := by
        let ρ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 j
        let w' : Fin (k + 1) → ZMod n := Fin.tail (v j ∘ ρ)
        have hz : v j j = 0 := by simpa only [v, Function.update_self] using (mem_filter.mp hj).2
        have hw' (l : Fin (k + 1)) : w' l ≠ 0 := by
          have hne : ρ l.succ ≠ j := by
            intro he
            have hr : ρ 0 = j := Equiv.swap_apply_left 0 j
            exact Fin.succ_ne_zero _ (ρ.injective (he.trans hr.symm))
          simpa only [w', Fin.tail, Function.comp_apply, v, Function.update_of_ne hne] using
            hunzero (ρ l.succ)
        rw [← sparseSum_reindex (v j) ρ, show v j ∘ ρ = Fin.cons (v j j) w' from swapHead (v j) j,
          hz, sparseSum_zero_cons, norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (ih (k + 1) (by omega) (by omega) w' hw') (by positivity)
      have haC : A.card ≤ k + 2 := by simpa only [Fintype.card_fin] using card_le_univ A
      have ha : (A.card : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast haC
      have hb : (B.card : ℝ) ≤ (k + 3 : ℕ) / 2 := by
        have h : (2 : ℝ) * B.card ≤ (k + 3 : ℕ) := by exact_mod_cast hbcard
        linarith
      have hsum : (∑ j : Fin (k + 2), ‖sparseSum (v j)‖) =
          (∑ j ∈ B, ‖sparseSum (v j)‖) + ∑ j ∈ A, ‖sparseSum (v j)‖ :=
        (Finset.sum_filter_add_sum_filter_not univ (fun j ↦ w j + r = 0) _).symm
      calc ‖sparseSum χ‖ ≤ ∑ j : Fin (k + 2), ‖sparseSum (v j)‖ := by
              rw [hmerge, norm_neg]
              exact norm_sum_le _ _
        _ ≤ (B.card : ℝ) * ((n - (k + 1) : ℕ) *
              ((9 / 10 : ℝ)^(k + 1) * sparseWeight n (k + 1))) +
              (A.card : ℝ) * ((9 / 10 : ℝ)^(k + 2) * sparseWeight n (k + 2)) := by
              rw [hsum]
              exact add_le_add ((sum_le_sum hnB).trans_eq (by simp [nsmul_eq_mul]))
                ((sum_le_sum hnA).trans_eq (by simp [nsmul_eq_mul]))
        _ ≤ (9 / 10 : ℝ)^(k + 1) * ((2 / 3 : ℝ) * sparseWeight n (k + 3)) +
              (9 / 10 : ℝ)^(k + 2) * ((1 / 9 : ℝ) * sparseWeight n (k + 3)) := by
              apply add_le_add
              · calc
                  _ ≤ ((k + 3 : ℕ) / 2 : ℝ) * ((n - (k + 1) : ℕ) *
                      ((9 / 10 : ℝ)^(k + 1) * sparseWeight n (k + 1))) := by
                    exact mul_le_mul_of_nonneg_right hb
                      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (sparseWeight_nonneg _ _)))
                  _ = (9 / 10 : ℝ)^(k + 1) * (((k + 3 : ℕ) / 2 : ℝ) *
                      (n - (k + 1) : ℕ) * sparseWeight n (k + 1)) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left (sparseWeight_twoStep n k hk) (by positivity)
              · calc
                  _ ≤ (k + 2 : ℕ) * ((9 / 10 : ℝ)^(k + 2) * sparseWeight n (k + 2)) :=
                    mul_le_mul_of_nonneg_right ha
                      (mul_nonneg (by positivity) (sparseWeight_nonneg _ _))
                  _ = (9 / 10 : ℝ)^(k + 2) * ((k + 2 : ℕ) * sparseWeight n (k + 2)) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left (sparseWeight_oneStep n k hk) (by positivity)
        _ ≤ (9 / 10 : ℝ)^(k + 3) * sparseWeight n (k + 3) := by
              change _ ≤ (9 / 10 : ℝ)^((k + 1) + 2) * sparseWeight n (k + 3)
              rw [show k + 2 = (k + 1) + 1 by omega, pow_add, pow_add]
              have h : (2 / 3 : ℝ) + (9 / 10) * (1 / 9) ≤ (9 / 10)^2 := by norm_num
              calc _ = (9 / 10 : ℝ)^(k + 1) * sparseWeight n (k + 1 + 2) *
                         ((2 / 3 : ℝ) + (9 / 10)^1 * (1 / 9)) := by ring
                _ ≤ _ := by
                  rw [pow_one, pow_add (9 / 10 : ℝ) (k + 1) 2]
                  have hx := mul_le_mul_of_nonneg_left h
                    (mul_nonneg (by positivity : 0 ≤ (9 / 10 : ℝ)^(k + 1))
                      (sparseWeight_nonneg n (k + 1 + 2)))
                  rw [show k + 3 = k + 1 + 2 by omega]
                  simpa only [mul_assoc, mul_left_comm, mul_comm] using hx

end CyclicCompleteMapping

/- The sparse Parseval estimate from a generating sum over agreeing permutations. -/

namespace EMM

open Finset
open scoped BigOperators Classical

noncomputable def nzCard {n : ℕ} [NeZero n] (χ : ZMod n → ZMod n) : ℕ :=
  (univ.filter fun x ↦ χ x ≠ 0).card

private lemma char_weighted {n : ℕ} [NeZero n] (t : ℂ) (v : ZMod n → ZMod n) :
    (∑ χ : ZMod n → ZMod n, t ^ nzCard χ * ψ n (∑ x, χ x * v x)) =
      ∏ x : ZMod n, ((if v x = 0 then (n : ℂ) * t else 0) + (1 - t)) := by
  have hf (χ : ZMod n → ZMod n) :
      (∏ x, (if χ x = 0 then 1 else t) * ψ n (χ x * v x)) =
      t ^ nzCard χ * ψ n (∑ x, χ x * v x) := by
    rw [prod_mul_distrib, ψ_sum]
    congr 1
    rw [prod_ite]
    simp [nzCard]
  have hsum (b : ZMod n) :
      (∑ a : ZMod n, (if a = 0 then 1 else t) * ψ n (a * b)) =
        (if b = 0 then (n : ℂ) * t else 0) + (1 - t) := by
    have h (a : ZMod n) :
        (if a = 0 then 1 else t) * ψ n (a * b) =
        t * ψ n (a * b) + if a = 0 then 1 - t else 0 := by
      split_ifs with ha
      · simp [ha, ψ_zero]
      · simp
    simp_rw [h, sum_add_distrib, ← mul_sum]
    have hψ := sum_ψ_mul n b
    simp_rw [mul_comm b] at hψ
    rw [hψ]
    simp only [sum_ite_eq', mem_univ, if_true, mul_ite, mul_zero]
    split_ifs <;> ring
  calc
    _ = ∑ χ : ZMod n → ZMod n, ∏ x, (if χ x = 0 then 1 else t) * ψ n (χ x * v x) := by
      refine sum_congr rfl fun χ _ ↦ ?_
      exact (hf χ).symm
    _ = _ := by
      rw [← Fintype.prod_sum (fun x (a : ZMod n) ↦ (if a = 0 then 1 else t) * ψ n (a * v x))]
      simp_rw [hsum]

lemma agreeingPerm_card {A : Type*} [Fintype A] [DecidableEq A]
    (s : Finset A) (p : Equiv.Perm A) :
    (univ.filter fun q : Equiv.Perm A ↦ ∀ x ∈ s, q x = p x).card =
      (Fintype.card A - s.card).factorial := by
  let H := fixingSubgroup (Equiv.Perm A) (s : Set A)
  have hH : Nat.card H = (Fintype.card A - s.card).factorial := by
    have hmul := Equiv.Perm.isMultiplyPretransitive A s.card
    have h := hmul.index_of_fixingSubgroup_mul (s := (s : Set A)) (k := s.card) (by simp)
    rw [← Nat.card_perm] at h
    change H.index * (Nat.card A - s.card).factorial = Nat.card (Equiv.Perm A) at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)
    rw [H.index_mul_card, ← h, Nat.card_eq_fintype_card]
  let e : {q : Equiv.Perm A // ∀ x ∈ s, q x = p x} ≃ H :=
    { toFun := fun q ↦ ⟨p⁻¹ * q.val, by
        intro x
        change p.symm (q.val x.val) = x.val
        rw [q.prop x.val x.prop, p.symm_apply_apply]⟩
      invFun := fun q ↦ ⟨p * q.val, fun x hx ↦ by
        change p (q.val x) = p x
        exact congrArg p (q.prop ⟨x, hx⟩)⟩
      left_inv := fun q ↦ Subtype.ext (by simp)
      right_inv := fun q ↦ Subtype.ext (by simp) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype] at hH
  exact hH

private lemma prod_agree_expand {A : Type*} [Fintype A] [DecidableEq A]
    (c d : ℂ) (p q : Equiv.Perm A) :
    (∏ x : A, ((if q x = p x then c else 0) + d)) =
      ∑ s ∈ (univ : Finset A).powerset,
        if ∀ x ∈ s, q x = p x then c ^ s.card * d ^ (Fintype.card A - s.card) else 0 := by
  rw [Finset.prod_add]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [prod_const, card_sdiff_of_subset (mem_powerset.mp hs), card_univ]
  by_cases h : ∀ x ∈ s, q x = p x
  · rw [if_pos h, prod_congr rfl (g := fun _ ↦ c) (fun x hx ↦ if_pos (h x hx)), prod_const]
  · rw [if_neg h]
    push Not at h
    obtain ⟨x, hx, hne⟩ := h
    rw [prod_eq_zero hx (if_neg hne), zero_mul]

private lemma F_mul_star_eq {n : ℕ} [NeZero n] (χ : ZMod n → ZMod n) :
    F n χ * star (F n χ) = (n.factorial : ℂ)⁻¹ ^ 2 *
      ∑ p : Equiv.Perm (ZMod n), ∑ q : Equiv.Perm (ZMod n),
        ψ n (∑ x, χ x * (q x - p x)) := by
  unfold F
  simp only [star_mul', star_inv₀, star_natCast, star_sum, ψ_conj, neg_neg]
  rw [mul_mul_mul_comm, ← pow_two]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← ψ_add, add_comm, ← sub_eq_add_neg, ← sum_sub_distrib]
  simp only [mul_sub]

private lemma weighted_complex {n : ℕ} [NeZero n] (t : ℂ) :
    (∑ χ : ZMod n → ZMod n, t ^ nzCard χ * (F n χ * star (F n χ))) =
      (n.factorial : ℂ)⁻¹ *
      ∑ j ∈ range (n + 1),
        (n.choose j : ℂ) * ((n : ℂ) * t) ^ j * (1 - t) ^ (n - j) * ((n - j).factorial : ℂ) := by
  let P := Equiv.Perm (ZMod n)
  let c : ℂ := n * t
  let d : ℂ := 1 - t
  let h (p q : P) (χ : ZMod n → ZMod n) :=
    t ^ nzCard χ * ψ n (∑ x, χ x * (q x - p x))
  let g (p q : P) (s : Finset (ZMod n)) :=
    if ∀ x ∈ s, q x = p x then c ^ s.card * d ^ (n - s.card) else 0
  have hswap (p : P) :
      (∑ χ : ZMod n → ZMod n, ∑ q : P, h p q χ) =
        ∑ q : P, ∑ χ : ZMod n → ZMod n, h p q χ := sum_comm
  have hχ (p q : P) : (∑ χ : ZMod n → ZMod n, h p q χ) =
      ∑ s ∈ (univ : Finset (ZMod n)).powerset, g p q s := by
    dsimp only [h]
    rw [char_weighted]
    simp_rw [sub_eq_zero]
    simpa only [g, ZMod.card, c, d] using prod_agree_expand c d p q
  have hg (p : P) (s : Finset (ZMod n)) :
      (∑ q : P, g p q s) = c ^ s.card * d ^ (n - s.card) * ((n - s.card).factorial : ℂ) := by
    dsimp only [g]
    rw [← sum_filter, sum_const, nsmul_eq_mul, agreeingPerm_card, ZMod.card, mul_comm]
  have hp (p : P) :
      (∑ q : P, ∑ χ : ZMod n → ZMod n, h p q χ) =
      ∑ j ∈ range (n + 1),
        (n.choose j : ℂ) * c ^ j * d ^ (n - j) * ((n - j).factorial : ℂ) := by
    simp_rw [hχ]
    rw [sum_comm]
    simp_rw [hg]
    rw [sum_powerset_apply_card (fun j ↦ c ^ j * d ^ (n - j) * ((n - j).factorial : ℂ)),
      card_univ, ZMod.card]
    simp only [nsmul_eq_mul, mul_assoc]
  calc
    _ = (n.factorial : ℂ)⁻¹ ^ 2 *
        ∑ χ : ZMod n → ZMod n, ∑ p : P, ∑ q : P, h p q χ := by
      simp_rw [F_mul_star_eq, mul_left_comm (t ^ _), ← mul_sum]
      congr 1
      refine sum_congr rfl fun χ _ ↦ ?_
      rw [Finset.mul_sum]
      exact sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
    _ = _ := by
      rw [sum_comm]
      simp_rw [hswap, hp]
      rw [sum_const, card_univ, Fintype.card_perm, ZMod.card, nsmul_eq_mul]
      dsimp only [c, d]
      field_simp [show (n.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n]

theorem energy_generating (n : ℕ) [NeZero n] (t : ℝ) (ht : t < 1) :
    (∑ χ : ZMod n → ZMod n, t ^ nzCard χ * ‖F n χ‖ ^ 2) =
      (1 - t)^n * ∑ j ∈ range (n + 1), (((n : ℝ) * t) / (1 - t))^j / (j.factorial : ℝ) := by
  have hc := weighted_complex (n := n) (t : ℂ)
  have hre (χ : ZMod n → ZMod n) :
      F n χ * star (F n χ) = ((‖F n χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hre] at hc
  have hr : (∑ χ : ZMod n → ZMod n, t ^ nzCard χ * ‖F n χ‖ ^ 2) =
      (n.factorial : ℝ)⁻¹ * ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) * ((n : ℝ) * t) ^ j * (1 - t) ^ (n - j) * ((n - j).factorial : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [Complex.ofReal_pow] using hc
  rw [hr, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := by have := mem_range.mp hj; omega
  have hh : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hmul : (1 - t)^n = (1 - t)^(n-j) * (1 - t)^j := by rw [← pow_add, Nat.sub_add_cancel hjn]
  rw [hmul, div_pow]
  field_simp [(sub_pos.mpr ht).ne']
  linear_combination ((n : ℝ) * t)^j * hh

end EMM

/- A bound for the energy on one sparse support layer. -/

namespace EMM

open Finset
open scoped BigOperators Classical

noncomputable def layer {n : ℕ} [NeZero n] (m : ℕ) : Finset (ZMod n → ZMod n) :=
  univ.filter fun χ ↦ nzCard χ = m

noncomputable def energy (n : ℕ) [NeZero n] (m : ℕ) : ℝ :=
  ∑ χ ∈ layer (n := n) m, ‖F n χ‖ ^ 2

lemma energy_nonneg (n : ℕ) [NeZero n] (m : ℕ) : 0 ≤ energy n m :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma log_cost_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 100) :
    Real.log (1 - t) + t / (1 - t) ≤ (53 / 100 : ℝ) * t ^ 2 := by
  have ht1 : 0 < 1 - t := by linarith
  have h := (le_abs_self _).trans
    (Real.abs_log_sub_add_sum_range_le (x := t) (by rw [abs_of_nonneg ht]; linarith) 2)
  norm_num [sum_range_succ, abs_of_nonneg ht] at h
  have hr : t ^ 3 / (1 - t) ≤ (3 / 200 : ℝ) * t ^ 2 := by
    apply (div_le_iff₀ ht1).mpr
    nlinarith only [mul_le_mul_of_nonneg_right
      (show t ≤ (3 / 200 : ℝ) * (1 - t) by linarith) (sq_nonneg t)]
  have htdiv : t / (1 - t) = t + t^2 + t^3 / (1 - t) := by
    field_simp [ht1.ne']
    ring
  rw [htdiv]
  linarith only [h, hr]

private lemma energy_mul_weight_bound (n m : ℕ) [NeZero n] {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1/100) :
    energy n m * t^m ≤ Real.exp ((53 / 100 : ℝ) * n * t^2) := by
  have ht1 : 0 < 1 - t := by linarith
  have hpart : ∑ χ ∈ layer (n := n) m, t ^ nzCard χ * ‖F n χ‖ ^ 2 =
      energy n m * t^m := by
    rw [energy, sum_mul]
    exact sum_congr rfl fun χ hχ ↦ by
      rw [show nzCard χ = m from (mem_filter.mp hχ).2, mul_comm]
  have hs : (1 - t)^n = Real.exp ((n : ℝ) * Real.log (1 - t)) := by
    rw [Real.exp_nat_mul, Real.exp_log ht1]
  rw [← hpart]
  calc
    _ ≤ ∑ χ : ZMod n → ZMod n, t ^ nzCard χ * ‖F n χ‖ ^ 2 :=
      sum_le_univ_sum_of_nonneg (s := layer m) (fun _ ↦ by positivity)
    _ ≤ (1 - t)^n * Real.exp ((n : ℝ) * t / (1-t)) := by
      rw [energy_generating n t (by linarith)]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)
    _ ≤ _ := by
      rw [hs, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc (n : ℝ) * Real.log (1 - t) + (n : ℝ) * t / (1 - t)
          = (n : ℝ) * (Real.log (1 - t) + t / (1 - t)) := by ring
        _ ≤ (n : ℝ) * ((53 / 100 : ℝ) * t^2) :=
          mul_le_mul_of_nonneg_left (log_cost_le ht ht') (by positivity)
        _ = _ := by ring

private lemma ratio_pow_le (n m : ℕ) (hm : 0 < m) (hs : 10000 * m ≤ n) :
    ((n : ℝ) / m)^m ≤ Real.exp ((m : ℝ) / 1000) * (n.choose m : ℝ) *
      ((m.factorial : ℝ) / (m : ℝ)^m) := by
  let a := (n + 1 - m : ℕ)
  have hstep : (n : ℝ) ≤ Real.exp (1 / 1000) * (a : ℝ) := by
    have hsmall : (10000 : ℝ) * (m : ℝ) ≤ n := by exact_mod_cast hs
    have ha : (a : ℝ) = n + 1 - (m : ℝ) := by
      dsimp [a]
      rw [Nat.cast_sub (show m ≤ n + 1 by omega), Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (1 + 1 / 1000 : ℝ) * (a : ℝ) := by rw [ha]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa [add_comm] using Real.add_one_le_exp (1/1000 : ℝ)) (by positivity)
  have hP : (n : ℝ)^m ≤ Real.exp ((m : ℝ) / 1000) * (a : ℝ)^m := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg n) hstep m
    rw [mul_pow, ← Real.exp_nat_mul] at h
    simpa only [show (m : ℝ) * (1 / 1000) = (m : ℝ) / 1000 by ring] using h
  have hchoose : (a : ℝ)^m ≤ (n.choose m : ℝ) * (m.factorial : ℝ) :=
    (div_le_iff₀ (by positivity)).mp (Nat.pow_le_choose m n (α := ℝ))
  rw [div_pow]
  calc
    _ ≤ Real.exp ((m : ℝ) / 1000) * ((n.choose m : ℝ) * (m.factorial : ℝ)) / (m : ℝ)^m := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact hP.trans (mul_le_mul_of_nonneg_left hchoose (Real.exp_pos _).le)
    _ = _ := by ring

private lemma factorial_ratio_le (m : ℕ) (hm : 0 < m) :
    (m.factorial : ℝ) / (m : ℝ)^m ≤ (Real.exp 1 * m) * Real.exp (-(m : ℝ)) := by
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1)^m :=
      factorial_le_e_mul_self_mul_pow m hm
    _ = _ := by
      rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg, div_eq_mul_inv]
      ring

/-- The normalized sum of squares on support size `m` grows like the square
root of the number of supports, with a small exponential loss. -/
theorem sparse_energy_bound (n m : ℕ) [NeZero n] (hm : 0 < m) (hs : 10000 * m ≤ n) :
    energy n m ≤ 10 * Real.exp ((m : ℝ)/16) * Real.sqrt (n.choose m : ℝ) := by
  let t := Real.sqrt ((m : ℝ) / n)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hsq : t^2 = (m : ℝ) / n := Real.sq_sqrt (by positivity)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t ≤ 1/100 := by
    have hdiv : (m : ℝ) / n ≤ (1 / 100 : ℝ)^2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have h : (10000 : ℝ) * (m : ℝ) ≤ n := by exact_mod_cast hs
      linarith
    nlinarith only [hsq, hdiv, ht]
  have h := energy_mul_weight_bound n m ht ht'
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [hsq, show (53 / 100 : ℝ) * n * ((m : ℝ) / n) = (53 / 100) * m by field_simp] at h
  have heq : t^m * t^m = ((m : ℝ) / n)^m := by rw [← mul_pow, ← sq, hsq]
  have h1 : energy n m ^ 2 ≤ Real.exp ((53 / 50 : ℝ) * m) * ((n : ℝ) / m)^m := by
    have hh := pow_le_pow_left₀ (mul_nonneg (energy_nonneg n m) (by positivity)) h 2
    rw [mul_pow, sq (t ^ m), heq, ← Real.exp_nat_mul] at hh
    have hpow : ((n : ℝ) / m)^m * ((m : ℝ) / n)^m = 1 := by
      rw [← mul_pow, show (n : ℝ) / m * ((m : ℝ) / n) = 1 by field_simp, one_pow]
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ ((n : ℝ) / m)^m by positivity)
    rw [mul_assoc, mul_comm (((m : ℝ) / n)^m), hpow, mul_one] at hh'
    simpa only [show ((2 : ℕ) : ℝ) * ((53 / 100 : ℝ) * m) = (53 / 50 : ℝ) * m by ring]
      using hh'
  have h2 : Real.exp ((53 / 50 : ℝ) * m) * ((n : ℝ) / m)^m ≤
      (n.choose m : ℝ) * (Real.exp 1 * m) * Real.exp ((61 / 1000 : ℝ) * m) := by
    calc
      _ ≤ Real.exp ((53 / 50 : ℝ) * m) *
          (Real.exp ((m : ℝ) / 1000) * (n.choose m : ℝ) * ((m.factorial : ℝ) / (m : ℝ)^m)) :=
        mul_le_mul_of_nonneg_left (ratio_pow_le n m hm hs) (by positivity)
      _ ≤ Real.exp ((53 / 50 : ℝ) * m) *
          (Real.exp ((m : ℝ) / 1000) * (n.choose m : ℝ) *
            ((Real.exp 1 * m) * Real.exp (-(m : ℝ)))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (factorial_ratio_le m hm) (by positivity)) (by positivity)
      _ = _ := by
        rw [show (61 / 1000 : ℝ) * m = (53 / 50 : ℝ) * m + (m : ℝ) / 1000 - (m : ℝ) by ring,
          sub_eq_add_neg, Real.exp_add, Real.exp_add]
        ring
  have hsmall : Real.exp 1 * (m : ℝ) ≤ 100 * Real.exp ((m : ℝ)/20) := by
    have hE : Real.exp 1 ≤ 3 := by
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have hM : (m : ℝ) ≤ 20 * Real.exp ((m : ℝ)/20) := by
      linarith only [Real.add_one_le_exp ((m : ℝ)/20)]
    calc
      _ ≤ (3 : ℝ) * (20 * Real.exp ((m : ℝ)/20)) :=
        mul_le_mul hE hM (Nat.cast_nonneg _) (by norm_num)
      _ ≤ _ := by linarith only [Real.exp_pos ((m : ℝ)/20)]
  have hfinal : energy n m ^ 2 ≤ (10 * Real.exp ((m : ℝ)/16) * Real.sqrt (n.choose m : ℝ))^2 := by
    refine (h1.trans h2).trans ?_
    calc
      _ ≤ (n.choose m : ℝ) * (100 * Real.exp ((m : ℝ)/20)) * Real.exp ((61 / 1000 : ℝ) * m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by positivity)
      _ = (n.choose m : ℝ) * 100 * Real.exp ((111 / 1000 : ℝ) * m) := by
        rw [show (111 / 1000 : ℝ) * m = (m : ℝ)/20 + (61 / 1000 : ℝ) * m by ring, Real.exp_add]
        ring
      _ ≤ (n.choose m : ℝ) * 100 * Real.exp ((m : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        push_cast
        ring_nf
  nlinarith only [hfinal, show 0 ≤ 10 * Real.exp ((m : ℝ)/16) * Real.sqrt (n.choose m : ℝ) by positivity]

end EMM

/- Counting the cycle constraints responsible for the main Fourier term. -/

namespace CyclicCompleteMapping

open Finset Equiv.Perm
open scoped BigOperators Classical

noncomputable abbrev CycleCount {A : Type*} [Fintype A] (τ : Equiv.Perm A) : ℕ :=
  Fintype.card (CycleClasses τ)

def IsPairing {A : Type*} (τ : Equiv.Perm A) : Prop :=
  Function.Involutive τ ∧ ∀ i, τ i ≠ i

noncomputable def cycleBlock {A : Type*} [Fintype A] (τ : Equiv.Perm A)
    (b : CycleClasses τ) : Finset A :=
  univ.filter fun i ↦ cycleClass τ i = b

@[simp] lemma mem_cycleBlock {A : Type*} [Fintype A] (τ : Equiv.Perm A)
    (i : A) (b : CycleClasses τ) : i ∈ cycleBlock τ b ↔ cycleClass τ i = b := by
  simp [cycleBlock]

@[simp] lemma cycle_class_perm {A : Type*} (τ : Equiv.Perm A) (i : A) :
    cycleClass τ (τ i) = cycleClass τ i :=
  (Quotient.sound (s := SameCycle.setoid τ) ⟨1, by simp⟩).symm

lemma sum_card_cycleBlock {A : Type*} [Fintype A] (τ : Equiv.Perm A) :
    (∑ b : CycleClasses τ, (cycleBlock τ b).card) = Fintype.card A := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset A)) (t := univ)
    (f := cycleClass τ) (fun _ _ ↦ mem_univ _)
  simpa [cycleBlock] using h.symm

lemma eq_or_pair_of_cycleClass {A : Type*} [Finite A] {τ : Equiv.Perm A}
    (hτ : IsPairing τ) {i j : A} (hij : cycleClass τ j = cycleClass τ i) :
    j = i ∨ j = τ i := by
  have h : τ.SameCycle i j := Quotient.exact hij.symm
  obtain ⟨l, hl⟩ := h.exists_nat_pow_eq
  rw [← hl]
  clear hl
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with h | h
    · exact Or.inr (congrArg τ h)
    · exact Or.inl ((congrArg τ h).trans (hτ.1 i))

lemma cycleBlock_eq_pair {A : Type*} [Fintype A] {τ : Equiv.Perm A}
    (hτ : IsPairing τ) (i : A) :
    cycleBlock τ (cycleClass τ i) = {i, τ i} := by
  ext j
  simp only [mem_cycleBlock, mem_insert, mem_singleton]
  exact ⟨eq_or_pair_of_cycleClass hτ, by rintro (rfl | rfl) <;> simp⟩

lemma cycleCount_pairing {A : Type*} [Fintype A] {τ : Equiv.Perm A}
    (hτ : IsPairing τ) : 2 * CycleCount τ = Fintype.card A := by
  have h (b : CycleClasses τ) : (cycleBlock τ b).card = 2 := by
    obtain ⟨i, rfl⟩ := cycleClass_surjective τ b
    rw [cycleBlock_eq_pair hτ i, card_insert_of_notMem (by simpa using (hτ.2 i).symm),
      card_singleton]
  simpa [h, mul_comm] using sum_card_cycleBlock τ

abbrev GoodCycles {n m : ℕ} (τ : Equiv.Perm (Fin m)) (χ : Fin m → ZMod n) : Prop :=
  ∀ b, cycleWeight τ χ b = 0

lemma pairing_of_good_cycles_eq {n m : ℕ} {τ : Equiv.Perm (Fin m)}
    {χ : Fin m → ZMod n} (hχ : ∀ i, χ i ≠ 0) (hg : GoodCycles τ χ)
    (hc : 2 * CycleCount τ = m) : IsPairing τ := by
  have hlo (b : CycleClasses τ) : 2 ≤ (cycleBlock τ b).card := by
    have hne : (cycleBlock τ b).Nonempty := by
      obtain ⟨i, hi⟩ := cycleClass_surjective τ b
      exact ⟨i, (mem_cycleBlock _ _ _).mpr hi⟩
    have hp := card_pos.mpr hne
    by_contra! hlt
    obtain ⟨i, hi⟩ := card_eq_one.mp (show (cycleBlock τ b).card = 1 by omega)
    have hz := hg b
    change (∑ j ∈ cycleBlock τ b, χ j) = 0 at hz
    rw [hi, sum_singleton] at hz
    exact hχ i hz
  have he (b : CycleClasses τ) : (cycleBlock τ b).card = 2 := by
    by_contra hne
    have hlt : (∑ _b : CycleClasses τ, (2 : ℕ)) < ∑ b, (cycleBlock τ b).card :=
      sum_lt_sum (fun b _ ↦ hlo b) ⟨b, mem_univ b, lt_of_le_of_ne (hlo b) (Ne.symm hne)⟩
    rw [sum_card_cycleBlock, Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul, mul_comm] at hlt
    change 2 * CycleCount τ < m at hlt
    omega
  have hnf (i : Fin m) : τ i ≠ i := by
    intro hh
    have hsub : cycleBlock τ (cycleClass τ i) ⊆ {i} := by
      intro j hj
      rw [mem_cycleBlock] at hj
      have hsame : τ.SameCycle i j := Quotient.exact hj.symm
      exact mem_singleton.mpr (hsame.eq_of_left hh).symm
    have hh := card_le_card hsub
    simp only [he, card_singleton] at hh
    omega
  refine ⟨fun i ↦ ?_, hnf⟩
  have hsub : {i, τ i} ⊆ cycleBlock τ (cycleClass τ i) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp
  have hset := eq_of_subset_of_card_le hsub (by
    rw [he, card_insert_of_notMem (by simpa using (hnf i).symm), card_singleton])
  have ht : τ (τ i) ∈ cycleBlock τ (cycleClass τ i) := by simp
  rw [← hset, mem_insert, mem_singleton] at ht
  exact ht.resolve_right (fun h ↦ hnf i (τ.injective h))

lemma goodCycles_pairing_iff {n m : ℕ} {τ : Equiv.Perm (Fin m)}
    (hτ : IsPairing τ) (χ : Fin m → ZMod n) :
    GoodCycles τ χ ↔ ∀ i, χ (τ i) = -χ i := by
  have he (i : Fin m) : cycleWeight τ χ (cycleClass τ i) = χ i + χ (τ i) := by
    change (∑ j ∈ cycleBlock τ (cycleClass τ i), χ j) = _
    rw [cycleBlock_eq_pair hτ]
    simp [(hτ.2 i).symm]
  refine ⟨fun h i ↦ ?_, fun h b ↦ ?_⟩
  · have hh := h (cycleClass τ i)
    rw [he, add_comm] at hh
    exact eq_neg_of_add_eq_zero_left hh
  · obtain ⟨i, rfl⟩ := cycleClass_surjective τ b
    rw [he, h, add_neg_cancel]

noncomputable def cycleRep {A : Type*} (τ : Equiv.Perm A) : CycleClasses τ → A :=
  Function.surjInv (cycleClass_surjective τ)

@[simp] lemma class_cycleRep {A : Type*} (τ : Equiv.Perm A) (b : CycleClasses τ) :
    cycleClass τ (cycleRep τ b) = b :=
  Function.surjInv_eq (cycleClass_surjective τ) b

private lemma same_on_pair {n m : ℕ} {τ : Equiv.Perm (Fin m)}
    (hτ : IsPairing τ) {χ η : Fin m → ZMod n} (hχ : GoodCycles τ χ) (hη : GoodCycles τ η)
    {i j : Fin m} (hij : cycleClass τ j = cycleClass τ i) (he : χ i = η i) :
    χ j = η j := by
  obtain rfl | rfl := eq_or_pair_of_cycleClass hτ hij
  · exact he
  · rw [(goodCycles_pairing_iff hτ χ).mp hχ, (goodCycles_pairing_iff hτ η).mp hη, he]

lemma card_good_pairing {n m : ℕ} [NeZero n] {τ : Equiv.Perm (Fin m)} (hτ : IsPairing τ) :
    Nat.card {χ : Fin m → ZMod n // (∀ i, χ i ≠ 0) ∧ GoodCycles τ χ} =
      (n - 1) ^ CycleCount τ := by
  let T := {a : ZMod n // a ≠ 0}
  let fe (f : CycleClasses τ → T) (i : Fin m) : ZMod n :=
    if i = cycleRep τ (cycleClass τ i) then (f (cycleClass τ i)).val else -(f (cycleClass τ i)).val
  have hrep (f : CycleClasses τ → T) (b : CycleClasses τ) : fe f (cycleRep τ b) = f b := by
    dsimp only [fe]
    rw [class_cycleRep, if_pos rfl]
  have hanti (f : CycleClasses τ → T) (i : Fin m) : fe f (τ i) = -fe f i := by
    have hi := eq_or_pair_of_cycleClass hτ (class_cycleRep τ (cycleClass τ i)).symm
    let j := cycleRep τ (cycleClass τ i)
    change i = j ∨ i = τ j at hi
    have hneq : τ i = j ↔ i ≠ j := by
      rcases hi with he | he
      · simp [he, hτ.2 j]
      · rw [he, hτ.1 j]
        simp [hτ.2 j]
    simp only [fe, cycle_class_perm, ← show j = cycleRep τ (cycleClass τ i) from rfl]
    by_cases h : i = j
    · simp [h, hτ.2 j]
    · simp [h, hneq.mpr h]
  let e : {χ : Fin m → ZMod n // (∀ i, χ i ≠ 0) ∧ GoodCycles τ χ} ≃
      (CycleClasses τ → T) :=
    { toFun := fun χ b ↦ ⟨χ.val (cycleRep τ b), χ.prop.1 _⟩
      invFun := fun f ↦ ⟨fe f, ⟨fun i ↦ by
        unfold fe
        split_ifs <;> simp [(f (cycleClass τ i)).prop],
          (goodCycles_pairing_iff hτ _).mpr (hanti f)⟩⟩
      left_inv := fun χ ↦ Subtype.ext (funext fun i ↦ by
        let f (b : CycleClasses τ) : T := ⟨χ.val (cycleRep τ b), χ.prop.1 _⟩
        change fe f i = χ.val i
        exact same_on_pair hτ ((goodCycles_pairing_iff hτ _).mpr (hanti f)) χ.prop.2
          (class_cycleRep τ (cycleClass τ i)).symm (hrep f _))
      right_inv := fun f ↦ funext fun b ↦ Subtype.ext (hrep f b) }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := CycleClasses τ),
    Nat.card_eq_fintype_card (α := T)]
  congr 1
  rw [Fintype.card_subtype_compl (· = (0 : ZMod n)),
    Fintype.card_unique (α := {x : ZMod n // x = 0}), ZMod.card]

lemma card_incompatible_pairings {n m : ℕ} [NeZero n] {τ υ : Equiv.Perm (Fin m)}
    (hτ : IsPairing τ) (hυ : IsPairing υ) (hne : τ ≠ υ) :
    Nat.card {χ : Fin m → ZMod n // GoodCycles τ χ ∧ GoodCycles υ χ} ≤
      n ^ (CycleCount τ - 1) := by
  obtain ⟨i, hi⟩ : ∃ i, τ i ≠ υ i := by
    by_contra! h
    exact hne (Equiv.ext h)
  have hcl : cycleClass τ (υ i) ≠ cycleClass τ i := by
    intro h
    exact (eq_or_pair_of_cycleClass hτ h).elim (hυ.2 i) (fun h' ↦ hi h'.symm)
  let T := {b : CycleClasses τ // b ≠ cycleClass τ (υ i)}
  let f (χ : {χ : Fin m → ZMod n // GoodCycles τ χ ∧ GoodCycles υ χ}) (b : T) : ZMod n :=
    χ.val (cycleRep τ b.val)
  have hf : Function.Injective f := by
    intro χ η h
    have he (j : Fin m) (hj : cycleClass τ j ≠ cycleClass τ (υ i)) : χ.val j = η.val j := by
      have hh := congrFun h (⟨cycleClass τ j, hj⟩ : T)
      exact same_on_pair hτ χ.prop.1 η.prop.1 (class_cycleRep τ _).symm hh
    have hv : χ.val (υ i) = η.val (υ i) := by
      rw [(goodCycles_pairing_iff hυ _).mp χ.prop.2,
        (goodCycles_pairing_iff hυ _).mp η.prop.2, he i hcl.symm]
    apply Subtype.ext
    funext j
    by_cases hj : cycleClass τ j = cycleClass τ (υ i)
    · exact same_on_pair hτ χ.prop.1 η.prop.1 hj hv
    · exact he j hj
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := T),
    Fintype.card_subtype_compl (· = cycleClass τ (υ i)),
    Fintype.card_unique (α := {b : CycleClasses τ // b = cycleClass τ (υ i)})] at h
  exact h

lemma pairing_iff_cycleType (k : ℕ) (τ : Equiv.Perm (Fin (2 * k))) :
    IsPairing τ ↔ τ.cycleType = Multiset.replicate k 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hp : τ ^ 2 = 1 := by
      apply Equiv.ext
      intro i
      simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h.1 i
    have ht := cycleType_of_pow_prime_eq_one hp
    have hs : τ.support = univ := by ext i; simp [mem_support, h.2]
    have hc := τ.sum_cycleType
    rw [ht, hs, card_univ, Fintype.card_fin] at hc
    simp only [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hc
    rw [ht, show τ.cycleType.card = k by omega]
  · have hp : τ ^ 2 = 1 := pow_prime_eq_one_iff.mpr (fun c hc ↦ by
      rw [h] at hc
      exact (Multiset.mem_replicate.mp hc).2)
    have hc : τ.support.card = 2 * k := by
      rw [← τ.sum_cycleType, h]
      simp [mul_comm]
    have hs : τ.support = univ := eq_univ_of_card _ (by simpa using hc)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [pow_two, Equiv.Perm.mul_apply] using congrArg (fun f : Equiv.Perm _ ↦ f i) hp
    · exact mem_support.mp (hs.symm ▸ mem_univ i)

lemma pairing_sign (k : ℕ) (τ : Equiv.Perm (Fin (2 * k))) (h : IsPairing τ) :
    ((τ.sign : ℤ) : ℂ) = (-1 : ℂ) ^ k := by
  have ht := (pairing_iff_cycleType k τ).mp h
  rw [sign_of_cycleType', ht, Multiset.map_replicate, Multiset.prod_replicate]
  norm_num

lemma pairing_card_mul (k : ℕ) :
    (univ.filter fun τ : Equiv.Perm (Fin (2 * k)) ↦ IsPairing τ).card * (2^k * k.factorial) =
      (2 * k).factorial := by
  simp_rw [pairing_iff_cycleType]
  have ht := card_of_cycleType_mul_eq (Fin (2 * k)) (Multiset.replicate k 2)
  have hh : (∏ j ∈ (Multiset.replicate k (2 : ℕ)).toFinset,
      ((Multiset.replicate k 2).count j).factorial) = k.factorial := by
    by_cases hk : k = 0
    · simp [hk]
    · rw [Multiset.toFinset_replicate, if_neg hk, prod_singleton, Multiset.count_replicate_self]
  have hs : (Multiset.replicate k (2 : ℕ)).sum = 2 * k := by simp [mul_comm]
  have hle : ∀ a ∈ Multiset.replicate k (2 : ℕ), 2 ≤ a := by
    intro a ha
    rw [(Multiset.mem_replicate.mp ha).2]
  have htest : (Multiset.replicate k (2 : ℕ)).sum ≤ Fintype.card (Fin (2 * k)) ∧
      ∀ a ∈ Multiset.replicate k (2 : ℕ), 2 ≤ a := ⟨by simp [hs], hle⟩
  rw [if_pos htest, hh, hs, Fintype.card_fin, Nat.sub_self, Nat.factorial_zero,
    Multiset.prod_replicate, one_mul] at ht
  exact ht

end CyclicCompleteMapping

/- Restriction to nonzero support, including the extension factor for a permutation. -/

namespace EMM

open Finset CyclicCompleteMapping
open scoped BigOperators Classical

lemma ψ_eq_stdAddChar (n : ℕ) [NeZero n] (a : ZMod n) :
    ψ n a = ZMod.stdAddChar a := by
  have ha : (a.val : ZMod n) = a := ZMod.natCast_zmod_val a
  rw [← ha, ψ_eq_exp_nat]
  simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N := n) (a.val : ℤ)).symm

lemma F_pos_character (n : ℕ) [NeZero n] (χ : ZMod n → ZMod n) :
    F n χ = (n.factorial : ℂ)⁻¹ *
      ∑ p : Equiv.Perm (ZMod n), ZMod.stdAddChar (∑ x, χ x * p x) := by
  unfold F
  congr 1
  let e : Equiv.Perm (ZMod n) ≃ Equiv.Perm (ZMod n) :=
    Equiv.mulLeft (Equiv.neg _)
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  rw [ψ_eq_stdAddChar, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun x _ ↦ by change -(χ x * p x) = χ x * (-p x); rw [mul_neg]

noncomputable def nzSupport {n : ℕ} [NeZero n] (χ : ZMod n → ZMod n) : Finset (ZMod n) :=
  univ.filter fun x ↦ χ x ≠ 0

@[simp] lemma mem_nzSupport {n : ℕ} [NeZero n] (χ : ZMod n → ZMod n) (x : ZMod n) :
    x ∈ nzSupport χ ↔ χ x ≠ 0 := by simp [nzSupport]

abbrev SupportSets (n m : ℕ) := {s : Finset (ZMod n) // s.card = m}
abbrev NonzeroFreq (n m : ℕ) := {w : Fin m → ZMod n // ∀ i, w i ≠ 0}

noncomputable def supportIndex {n m : ℕ} (s : SupportSets n m) : (s.val : Type) ≃ Fin m :=
  s.val.equivFinOfCardEq s.prop

noncomputable def supportRestrict {n m : ℕ} [NeZero n]
    (χ : {χ : ZMod n → ZMod n // nzCard χ = m}) : NonzeroFreq n m :=
  let s : SupportSets n m := ⟨nzSupport χ.val, χ.prop⟩
  ⟨fun i ↦ χ.val ((supportIndex s).symm i), fun i ↦
    (mem_nzSupport χ.val _).mp ((supportIndex s).symm i).prop⟩

noncomputable def extendSupport {n m : ℕ} (s : SupportSets n m)
    (w : NonzeroFreq n m) (x : ZMod n) : ZMod n :=
  if hx : x ∈ s.val then w.val (supportIndex s ⟨x, hx⟩) else 0

@[simp] lemma nzSupport_extendSupport {n m : ℕ} [NeZero n]
    (s : SupportSets n m) (w : NonzeroFreq n m) : nzSupport (extendSupport s w) = s.val := by
  ext x
  rw [mem_nzSupport]
  by_cases hx : x ∈ s.val <;> simp [extendSupport, hx, w.prop]

noncomputable def splitSupport (n m : ℕ) [NeZero n] :
    {χ : ZMod n → ZMod n // nzCard χ = m} ≃ SupportSets n m × NonzeroFreq n m where
  toFun χ := ⟨⟨nzSupport χ.val, χ.prop⟩, supportRestrict χ⟩
  invFun p := ⟨extendSupport p.1 p.2, by
    change (nzSupport (extendSupport p.1 p.2)).card = m
    rw [nzSupport_extendSupport]
    exact p.1.prop⟩
  left_inv χ := by
    apply Subtype.ext
    funext x
    change extendSupport ⟨nzSupport χ.val, χ.prop⟩ (supportRestrict χ) x = χ.val x
    by_cases hx : x ∈ nzSupport χ.val
    · simp [extendSupport, supportRestrict, hx]
    · simpa [extendSupport, hx] using
        (not_ne_iff.mp (mt (mem_nzSupport χ.val x).mpr hx)).symm
  right_inv := by
    rintro ⟨s, w⟩
    have hs := nzSupport_extendSupport s w
    apply Prod.ext
    · exact Subtype.ext hs
    · apply Subtype.ext
      funext i
      have hS : (⟨nzSupport (extendSupport s w), by rw [hs]; exact s.prop⟩ : SupportSets n m) = s :=
        Subtype.ext hs
      change extendSupport s w ((supportIndex ⟨nzSupport (extendSupport s w), _⟩).symm i) = w.val i
      rw [hS]
      simp [extendSupport]

lemma card_supportSets (n m : ℕ) [NeZero n] :
    Fintype.card (SupportSets n m) = n.choose m := by
  rw [Fintype.card_subtype]
  have h : (univ.filter fun s : Finset (ZMod n) ↦ s.card = m) =
      (univ : Finset (ZMod n)).powersetCard m := by ext s; simp
  rw [h, card_powersetCard, card_univ, ZMod.card]

lemma support_normalization {n m : ℕ} [NeZero n]
    (χ : {χ : ZMod n → ZMod n // nzCard χ = m}) :
    F n χ.val = sparseSum (supportRestrict χ).val / (n.descFactorial m : ℂ) := by
  let s := nzSupport χ.val
  have hs : s.card = m := χ.prop
  let e := supportIndex (⟨s, hs⟩ : SupportSets n m)
  let j : Fin m ↪ ZMod n := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  let P := Equiv.Perm (ZMod n)
  let V := Fin m ↪ ZMod n
  let w := (supportRestrict χ).val
  let r (p : P) : V := j.trans p.toEmbedding
  let term (v : V) := ZMod.stdAddChar (∑ i, w i * v i)
  have hu : m ≤ n := by
    simpa [hs, ZMod.card] using (card_le_univ s)
  have hdot (p : P) : (∑ x, χ.val x * p x) = ∑ i, w i * r p i := by
    calc
      _ = ∑ x ∈ s, χ.val x * p x := by
        symm
        apply sum_subset (subset_univ s)
        intro x _ hx
        have hz : χ.val x = 0 := not_ne_iff.mp (mt (mem_nzSupport χ.val x).mpr hx)
        rw [hz, zero_mul]
      _ = ∑ x : s, χ.val x * p x := (sum_attach s _).symm
      _ = _ := Fintype.sum_equiv e _ _ fun x ↦ by
        change χ.val x.val * p x.val = χ.val (e.symm (e x)).val * p (e.symm (e x)).val
        rw [e.symm_apply_apply]
  have hcard (a : V) : (univ.filter fun p : P ↦ r p = a).card = (n - m).factorial := by
    obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair j a j.injective a.injective
    have hp' : r p = a := Function.Embedding.ext hp
    have he : (univ.filter fun q : P ↦ r q = a) =
        univ.filter fun q : P ↦ ∀ x ∈ s, q x = p x := by
      ext q
      simp only [mem_filter, mem_univ, true_and, ← hp']
      constructor
      · intro h x hx
        have hh := congrArg (fun f : V ↦ f (e ⟨x, hx⟩)) h
        change q (e.symm (e ⟨x,hx⟩)).val = p (e.symm (e ⟨x,hx⟩)).val at hh
        simpa only [Equiv.symm_apply_apply] using hh
      · intro h
        exact Function.Embedding.ext fun i ↦ h _ (e.symm i).prop
    rw [he, agreeingPerm_card, ZMod.card, hs]
  rw [F_pos_character]
  simp_rw [hdot]
  change (n.factorial : ℂ)⁻¹ * (∑ p : P, term (r p)) = _
  rw [← sum_fiberwise univ r (fun p ↦ term (r p))]
  have hterm (v : V) : (∑ p ∈ univ.filter (fun p : P ↦ r p = v), term (r p)) =
      ((n-m).factorial : ℂ) * term v := by
    calc
      _ = ∑ _p ∈ univ.filter (fun p : P ↦ r p = v), term v :=
        sum_congr rfl fun p hp ↦ congrArg term (mem_filter.mp hp).2
      _ = _ := by rw [sum_const, hcard, nsmul_eq_mul]
  simp_rw [hterm, ← mul_sum]
  change (n.factorial : ℂ)⁻¹ * (((n - m).factorial : ℂ) * sparseSum w) = _
  have hfa : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hd : (n.descFactorial m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hu).ne'
  have he : ((n - m).factorial : ℂ) * (n.descFactorial m : ℂ) = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hu
  field_simp
  linear_combination sparseSum w * he

private lemma weight_mul_sqrt_choose (n m : ℕ) :
    sparseWeight n m * Real.sqrt (n.choose m : ℝ) = (n.descFactorial m : ℝ) := by
  unfold sparseWeight
  rw [← Real.sqrt_mul (by positivity)]
  have h : (n.descFactorial m : ℝ) = (m.factorial : ℝ) * (n.choose m : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n m
  rw [mul_assoc, ← h, ← sq, Real.sqrt_sq (by positivity)]

lemma F_norm_sparse {n m : ℕ} [NeZero n] (hn : Odd n) (hm : 100 * m ≤ n)
    (χ : ZMod n → ZMod n) (hχ : nzCard χ = m) :
    ‖F n χ‖ ≤ (9 / 10 : ℝ)^m / Real.sqrt (n.choose m : ℝ) := by
  let w := supportRestrict ⟨χ, hχ⟩
  have hchoose : 0 < Real.sqrt (n.choose m : ℝ) := Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hd : 0 < (n.descFactorial m : ℝ) := Nat.cast_pos.mpr
    (Nat.descFactorial_pos.mpr (by omega))
  rw [show F n χ = _ from support_normalization (⟨χ, hχ⟩ : {χ // nzCard χ = m}),
    norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ (9 / 10 : ℝ)^m * sparseWeight n m := sparseSum_norm_small hn m hm w.val w.prop
    _ = _ := by
      rw [← weight_mul_sqrt_choose n m]
      field_simp

/-- A geometric envelope for the sum of cubes on a sparse layer. -/
theorem sparse_cube_layer_bound {n m : ℕ} [NeZero n] (hn : Odd n)
    (hm : 0 < m) (hs : 10000 * m ≤ n) :
    (∑ χ ∈ layer (n := n) m, ‖F n χ‖ ^ 3) ≤ 10 * (24 / 25 : ℝ)^m := by
  let b := Real.sqrt (n.choose m : ℝ)
  have hb : 0 < b := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hE : Real.exp (1/16 : ℝ) ≤ 16/15 :=
    (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)
  calc
    _ ≤ ∑ χ ∈ layer (n := n) m, ((9 / 10 : ℝ)^m / b) * ‖F n χ‖ ^ 2 := by
      apply sum_le_sum
      intro χ hχ
      rw [pow_succ, mul_comm (‖F n χ‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (F_norm_sparse hn (by omega) χ (mem_filter.mp hχ).2) (sq_nonneg _)
    _ = ((9 / 10 : ℝ)^m / b) * energy n m := by rw [energy, mul_sum]
    _ ≤ ((9 / 10 : ℝ)^m / b) * (10 * Real.exp ((m : ℝ)/16) * b) :=
      mul_le_mul_of_nonneg_left (sparse_energy_bound n m hm hs) (by positivity)
    _ = 10 * ((9 / 10 : ℝ) * Real.exp (1/16))^m := by
      rw [mul_pow, ← Real.exp_nat_mul, show (m : ℝ) * (1 / 16) = (m : ℝ)/16 by ring]
      field_simp [hb.ne']
    _ ≤ _ := by
      gcongr
      linarith

noncomputable def sparseCube (n m : ℕ) [NeZero n] : ℂ :=
  ∑ w : NonzeroFreq n m, sparseSum w.val ^ 3

noncomputable def cubeLayer (n m : ℕ) [NeZero n] : ℝ :=
  ∑ χ ∈ layer (n := n) m, (F_re n χ)^3

lemma cubeLayer_eq (n m : ℕ) [NeZero n] :
    cubeLayer n m = (n.choose m : ℝ) * (sparseCube n m).re / (n.descFactorial m : ℝ)^3 := by
  have hc : (∑ χ ∈ layer (n := n) m, F n χ ^ 3) =
      (((n.choose m : ℝ) / (n.descFactorial m : ℝ)^3 : ℝ) : ℂ) * sparseCube n m := by
    rw [layer, ← sum_subtype_eq_sum_filter, subtype_univ]
    have h := Fintype.sum_equiv (splitSupport n m) (fun χ ↦ F n χ.val ^ 3)
      (fun p ↦ (sparseSum p.2.val / (n.descFactorial m : ℂ))^3) (fun χ ↦ by
        rw [support_normalization]
        rfl)
    rw [h, Fintype.sum_prod_type]
    simp only [div_pow, ← sum_div, sparseCube, sum_const, card_univ,
      card_supportSets, nsmul_eq_mul]
    push_cast
    ring
  have h := congrArg Complex.re hc
  simpa only [Complex.re_sum, ← ofReal_F_re, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, div_mul_eq_mul_div, cubeLayer] using h

end EMM

/- The fixed-support limit by expanding the cube of the signed cycle formula. -/

namespace EMM

open Finset Filter CyclicCompleteMapping
open scoped BigOperators Classical Topology

abbrev PermTriple (m : ℕ) := Fin 3 → Equiv.Perm (Fin m)

noncomputable def permSign {m : ℕ} (τ : Equiv.Perm (Fin m)) : ℝ := (τ.sign : ℤ)

def PairingDiagonal {m : ℕ} (t : PermTriple m) : Prop :=
  IsPairing (t 0) ∧ ∀ i, t i = t 0

abbrev CycleSolutions (n : ℕ) {m : ℕ} (t : PermTriple m) :=
  {w : NonzeroFreq n m // ∀ i, GoodCycles (t i) w.val}

noncomputable def totalCycles {m : ℕ} (t : PermTriple m) : ℕ :=
  ∑ i, CycleCount (t i)

noncomputable def cycleTerm (n : ℕ) {m : ℕ} (t : PermTriple m) : ℝ :=
  (∏ i, permSign (t i)) * (n : ℝ)^totalCycles t * (Nat.card (CycleSolutions n t) : ℝ)

noncomputable def diagTerm {m : ℕ} (t : PermTriple m) : ℝ :=
  if PairingDiagonal t then permSign (t 0) ^ 3 else 0

lemma abs_permSign {m : ℕ} (τ : Equiv.Perm (Fin m)) : |permSign τ| = 1 := by
  rcases Int.units_eq_one_or τ.sign with h | h <;> simp [permSign, h]

lemma abs_cycleTerm (n m : ℕ) (t : PermTriple m) :
    |cycleTerm n t| = (n : ℝ)^totalCycles t * (Nat.card (CycleSolutions n t) : ℝ) := by
  simp only [cycleTerm, abs_mul, Finset.abs_prod, abs_permSign, prod_const_one,
    one_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) ^ totalCycles t by positivity),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]

lemma sparseCube_re_eq_terms (n m : ℕ) [NeZero n] :
    (sparseCube n m).re = ∑ t : PermTriple m, cycleTerm n t := by
  let q (τ : Equiv.Perm (Fin m)) (w : NonzeroFreq n m) : ℂ :=
    if GoodCycles τ w.val then (permSign τ : ℂ) * (n : ℂ)^CycleCount τ else 0
  have hq (w : NonzeroFreq n m) : sparseSum w.val = ∑ τ, q τ w := by
    rw [sparseSum_eq_sum_permutations]
    refine sum_congr rfl fun τ _ ↦ ?_
    dsimp [q, permSign]
    simp only [mul_ite, mul_zero]
  have hprod (w : NonzeroFreq n m) (t : PermTriple m) :
      (∏ i : Fin 3, q (t i) w) =
        if ∀ i, GoodCycles (t i) w.val then
          ((∏ i, permSign (t i)) * (n : ℝ)^totalCycles t : ℝ) else 0 := by
    by_cases h : ∀ i, GoodCycles (t i) w.val
    · simp only [q, if_pos (h _), if_pos h, prod_mul_distrib, prod_pow_eq_pow_sum, totalCycles]
      push_cast
      rfl
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) (by simp [q, hi])
  have hcube (w : NonzeroFreq n m) : sparseSum w.val ^ 3 =
      ∑ t : PermTriple m, ∏ i : Fin 3, q (t i) w := by
    rw [hq, ← Fintype.prod_sum (fun (_ : Fin 3) τ ↦ q τ w)]
    simp
  have hc (t : PermTriple m) : (∑ w : NonzeroFreq n m, ∏ i : Fin 3, q (t i) w) =
      (cycleTerm n t : ℂ) := by
    simp_rw [hprod]
    rw [← Complex.ofReal_sum]
    congr 1
    rw [← sum_filter, sum_const, nsmul_eq_mul, cycleTerm]
    have hC : (univ.filter (fun w : NonzeroFreq n m ↦ ∀ i, GoodCycles (t i) w.val)).card =
        Nat.card (CycleSolutions n t) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hC]
    ring
  unfold sparseCube
  simp_rw [hcube]
  rw [sum_comm]
  simp_rw [hc, Complex.re_sum, Complex.ofReal_re]

private lemma cycleSolution_le (n m : ℕ) [NeZero n] (t : PermTriple m) (i : Fin 3) :
    Nat.card (CycleSolutions n t) ≤ n^(m - CycleCount (t i)) := by
  have hh := card_cycleWeight_zero (n := n) (t i)
  rw [Nat.card_eq_fintype_card (α := CycleClasses (t i))] at hh
  rw [← hh]
  exact Nat.card_le_card_of_injective
    (fun w : CycleSolutions n t ↦ (⟨w.val.val, w.prop i⟩ : {χ : Fin m → ZMod n // GoodCycles (t i) χ}))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext
      (congrArg (fun z : {χ : Fin m → ZMod n // GoodCycles (t i) χ} ↦ z.val) h)))

private lemma diagonalCycle_card (n m : ℕ) [NeZero n] (t : PermTriple m) (h : PairingDiagonal t) :
    Nat.card (CycleSolutions n t) = (n-1)^CycleCount (t 0) := by
  let e : CycleSolutions n t ≃ {χ : Fin m → ZMod n // (∀ i, χ i ≠ 0) ∧ GoodCycles (t 0) χ} :=
    { toFun := fun w ↦ ⟨w.val.val, w.val.prop, w.prop 0⟩
      invFun := fun w ↦ ⟨⟨w.val, w.prop.1⟩, fun i ↦ by rw [h.2 i]; exact w.prop.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).trans (card_good_pairing h.1)

private lemma productCard_lt_power (n m : ℕ) [NeZero n] (t : PermTriple m)
    (hnd : ¬ PairingDiagonal t) :
    n * n ^ totalCycles t * Nat.card (CycleSolutions n t) ≤ n ^ (2*m) := by
  by_cases hne : Nonempty (CycleSolutions n t)
  · obtain ⟨w⟩ := hne
    have hcc (i : Fin 3) : 2 * CycleCount (t i) ≤ m :=
      two_mul_card_cycles_le w.val.prop (w.prop i)
    by_cases hsmall : ∃ i, 1 + totalCycles t + (m - CycleCount (t i)) ≤ 2*m
    · obtain ⟨i, hi⟩ := hsmall
      calc
        _ ≤ n * n ^ totalCycles t * n ^ (m - CycleCount (t i)) :=
          Nat.mul_le_mul_left _ (cycleSolution_le n m t i)
        _ = n ^ (1 + totalCycles t + (m - CycleCount (t i))) := by simp [pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (NeZero.pos n) hi
    · push Not at hsmall
      have hsum : totalCycles t = CycleCount (t 0) + CycleCount (t 1) + CycleCount (t 2) :=
        Fin.sum_univ_three _
      have heq (i : Fin 3) : 2 * CycleCount (t i) = m := by
        have h0 := hcc 0
        have h1 := hcc 1
        have h2 := hcc 2
        have h0' := hsmall 0
        have h1' := hsmall 1
        have h2' := hsmall 2
        have h₀ : 2 * CycleCount (t 0) = m := by omega
        have h₁ : 2 * CycleCount (t 1) = m := by omega
        have h₂ : 2 * CycleCount (t 2) = m := by omega
        fin_cases i
        · exact h₀
        · exact h₁
        · exact h₂
      have hp (i : Fin 3) : IsPairing (t i) :=
        pairing_of_good_cycles_eq w.val.prop (w.prop i) (heq i)
      have hn : ∃ i, t 0 ≠ t i := by
        by_contra! he
        exact hnd ⟨hp 0, fun i ↦ (he i).symm⟩
      obtain ⟨i, hi⟩ := hn
      have ho : Nat.card (CycleSolutions n t) ≤ n ^ (CycleCount (t 0) - 1) :=
        (Nat.card_le_card_of_injective
          (fun w : CycleSolutions n t ↦
            (⟨w.val.val, w.prop 0, w.prop i⟩ : {χ : Fin m → ZMod n // GoodCycles (t 0) χ ∧ GoodCycles (t i) χ}))
          (fun _ _ h ↦ Subtype.ext (Subtype.ext
            (congrArg (fun z : {χ : Fin m → ZMod n // GoodCycles (t 0) χ ∧ GoodCycles (t i) χ} ↦ z.val) h)))).trans
            (card_incompatible_pairings (hp 0) (hp i) hi)
      have hpos : 0 < CycleCount (t 0) := by
        by_contra! hz
        have hm : m = 0 := by have := heq 0; omega
        have h : Subsingleton (Equiv.Perm (Fin m)) := by rw [hm]; infer_instance
        exact hi (Subsingleton.elim _ _)
      calc
        _ ≤ n * n ^ totalCycles t * n ^ (CycleCount (t 0) - 1) := Nat.mul_le_mul_left _ ho
        _ = n ^ (1 + totalCycles t + (CycleCount (t 0) - 1)) := by simp [pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (NeZero.pos n) (by
          have h0 := heq 0
          have h1 := heq 1
          have h2 := heq 2
          omega)
  · let : IsEmpty (CycleSolutions n t) := not_nonempty_iff.mp hne
    simp

private lemma term_eq_diagonal (n m : ℕ) [NeZero n] (t : PermTriple m) (h : PairingDiagonal t) :
    cycleTerm n t / (n : ℝ)^(2*m) =
      permSign (t 0)^3 * (1 - (n : ℝ)⁻¹)^CycleCount (t 0) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  let c := CycleCount (t 0)
  have hc : 2*c = m := (cycleCount_pairing h.1).trans (Fintype.card_fin _)
  have htot : totalCycles t = 3*c := by simp [totalCycles, h.2, c]
  have hs : (∏ i : Fin 3, permSign (t i)) = permSign (t 0)^3 := by simp [h.2]
  have hdiv : (1 - (n : ℝ)⁻¹) = ((n : ℝ) - 1) / n := by field_simp
  rw [cycleTerm, diagonalCycle_card n m t h, hs, htot, ← show c = CycleCount (t 0) from rfl,
    Nat.cast_pow, Nat.cast_sub (by have := NeZero.pos n; omega : 1 ≤ n), Nat.cast_one,
    show 2*m = 3*c+c by omega, pow_add, hdiv, div_pow]
  field_simp

theorem cycleTerm_tendsto (m : ℕ) (t : PermTriple m) :
    Tendsto (fun n : ℕ ↦ cycleTerm n t / (n : ℝ)^(2*m)) atTop (𝓝 (diagTerm t)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  by_cases h : PairingDiagonal t
  · rw [diagTerm, if_pos h]
    have hlim : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    refine ((hlim.pow (CycleCount (t 0))).const_mul (permSign (t 0)^3)).congr' ?_ |>.trans ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      let : NeZero n := ⟨hn.ne'⟩
      exact (term_eq_diagonal n m t h).symm
    · simp
  · rw [diagTerm, if_neg h, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let : NeZero n := ⟨hn.ne'⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_div, abs_cycleTerm, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^(2*m))]
    have hp : (n : ℝ) * (n : ℝ)^totalCycles t * (Nat.card (CycleSolutions n t) : ℝ) ≤
        (n : ℝ)^(2*m) := by exact_mod_cast productCard_lt_power n m t h
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ (by positivity) hnR).mpr (by linarith only [hp])

noncomputable def diagMass (m : ℕ) : ℝ := ∑ t : PermTriple m, diagTerm t

lemma diagMass_of_odd {m : ℕ} (hm : Odd m) : diagMass m = 0 := by
  unfold diagMass diagTerm
  apply sum_eq_zero
  intro t _
  apply if_neg
  intro h
  have hC : 2 * CycleCount (t 0) = m :=
    (cycleCount_pairing h.1).trans (Fintype.card_fin _)
  obtain ⟨j, hj⟩ := hm
  omega

lemma diagMass_of_even (k : ℕ) :
    diagMass (2*k) = ((2*k).factorial : ℝ) * ((-(1/2) : ℝ)^k / (k.factorial : ℝ)) := by
  let m := 2 * k
  have hcard : Fintype.card {τ : Equiv.Perm (Fin m) // IsPairing τ} * (2^k * k.factorial) =
      m.factorial := by rw [Fintype.card_subtype]; exact pairing_card_mul k
  have he : {t : PermTriple m // PairingDiagonal t} ≃ {τ : Equiv.Perm (Fin m) // IsPairing τ} :=
    { toFun := fun t ↦ ⟨t.val 0, t.prop.1⟩
      invFun := fun τ ↦ ⟨fun _ ↦ τ.val, τ.prop, fun _ ↦ rfl⟩
      left_inv := fun t ↦ Subtype.ext (funext fun i ↦ (t.prop.2 i).symm)
      right_inv := fun _ ↦ rfl }
  have hsign (τ : {τ : Equiv.Perm (Fin m) // IsPairing τ}) : permSign τ.val ^ 3 = (-1 : ℝ)^k := by
    have h1 : permSign τ.val = (-1 : ℝ)^k := by
      apply Complex.ofReal_injective
      push_cast
      exact pairing_sign k τ.val τ.prop
    have h3 : permSign τ.val ^ 3 = permSign τ.val := by
      rcases Int.units_eq_one_or τ.val.sign with h | h <;> norm_num [permSign, h]
    exact h3.trans h1
  have h : diagMass m = (Fintype.card {τ : Equiv.Perm (Fin m) // IsPairing τ} : ℝ) * (-1 : ℝ)^k := by
    simp only [diagMass, diagTerm]
    rw [← sum_filter, ← sum_subtype_eq_sum_filter, subtype_univ]
    have hh := Fintype.sum_equiv he (fun t ↦ permSign (t.val 0)^3) (fun _ ↦ (-1 : ℝ)^k)
      (fun t ↦ hsign ⟨t.val 0, t.prop.1⟩)
    rw [hh, sum_const, card_univ, nsmul_eq_mul]
  rw [h]
  have hh : (Fintype.card {τ : Equiv.Perm (Fin m) // IsPairing τ} : ℝ) *
      ((2 : ℝ)^k * (k.factorial : ℝ)) = (m.factorial : ℝ) := by exact_mod_cast hcard
  change _ = (m.factorial : ℝ) * _
  rw [← hh, show (-(1/2) : ℝ) = (-1 : ℝ)/2 by norm_num, div_pow]
  field_simp

end EMM

/- Fixed-cutoff limits for the major arcs. -/

namespace EMM

open Finset Filter Asymptotics
open scoped BigOperators Topology Classical

noncomputable def layerSeq (m n : ℕ) : ℝ :=
  if h : n = 0 then 0 else
    let : NeZero n := ⟨h⟩
    cubeLayer n m

lemma tendsto_layerSeq (m : ℕ) :
    Tendsto (layerSeq m) atTop (𝓝 (diagMass m / (m.factorial : ℝ))) := by
  have hd0 : ∀ᶠ n : ℕ in atTop, (n.descFactorial m : ℝ) ≠ 0 :=
    (eventually_ge_atTop m).mono fun n hn ↦
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hn).ne'
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ)^m / (n.descFactorial m : ℝ)) atTop (𝓝 1) := by
    simpa only [Pi.div_def] using
      (isEquivalent_iff_tendsto_one hd0).mp (isEquivalent_descFactorial m).symm
  have ht : Tendsto (fun n : ℕ ↦ ∑ t : PermTriple m, cycleTerm n t / (n : ℝ)^(2*m))
      atTop (𝓝 (diagMass m)) :=
    tendsto_finsetSum _ (fun t _ ↦ cycleTerm_tendsto m t)
  have hh := (hratio.pow 2).mul (ht.div_const (m.factorial : ℝ))
  simp only [one_pow, one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hd0] with n hn hd
  let : NeZero n := ⟨hn.ne'⟩
  rw [layerSeq, dif_neg hn.ne', cubeLayer_eq, sparseCube_re_eq_terms, ← sum_div]
  have hchoose : (n.choose m : ℝ) = (n.descFactorial m : ℝ) / (m.factorial : ℝ) := by
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n m).symm
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hchoose, show 2*m = m*2 by ring, pow_mul, div_pow]
  field_simp

noncomputable def majorSeq (M n : ℕ) : ℝ :=
  ∑ m ∈ range (2*M+1), layerSeq m n

noncomputable def exponentialPartial (M : ℕ) : ℝ :=
  ∑ j ∈ range (M+1), (-(1/2) : ℝ)^j / (j.factorial : ℝ)

private lemma sum_diagMass (M : ℕ) :
    ∑ m ∈ range (2*M+1), diagMass m / (m.factorial : ℝ) = exponentialPartial M := by
  induction M with
  | zero =>
    have h := diagMass_of_even 0
    simpa [exponentialPartial] using h
  | succ M ih =>
    rw [show 2*(M+1)+1 = (2*M+1+1)+1 by omega, sum_range_succ, sum_range_succ, ih]
    have ho : Odd (2*M+1) := ⟨M, by ring⟩
    rw [diagMass_of_odd ho, zero_div, add_zero,
      show 2*M+1+1 = 2*(M+1) by omega, diagMass_of_even (M+1),
      mul_comm, mul_div_cancel_right₀ _ (by positivity)]
    exact (sum_range_succ _ _).symm

theorem tendsto_majorSeq (M : ℕ) :
    Tendsto (majorSeq M) atTop (𝓝 (exponentialPartial M)) := by
  rw [← sum_diagMass]
  exact tendsto_finsetSum _ fun m _ ↦ tendsto_layerSeq m

lemma tendsto_exponentialPartial :
    Tendsto exponentialPartial atTop (𝓝 (Real.exp (-(1/2)))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (-(1/2) : ℝ)).tendsto_sum_nat
  rw [Real.exp_eq_exp_ℝ] at *
  exact h.comp (tendsto_add_atTop_nat 1)

end EMM

/- Low-entropy frequency orbits have a unique dominant frequency. -/

namespace EMM

open Finset
open scoped BigOperators Classical

noncomputable def defect {n : ℕ} [NeZero n] (χ : ZMod n → ZMod n) (a : ZMod n) : ℕ :=
  (univ.filter fun x ↦ χ x ≠ a).card

abbrev CloseToConstant {n : ℕ} [NeZero n] (K : ℕ) (χ : ZMod n → ZMod n) : Prop :=
  ∃ a, defect χ a ≤ K

lemma defect_eq_nzCard {n : ℕ} [NeZero n] (χ : ZMod n → ZMod n) (a : ZMod n) :
    defect χ a = nzCard (fun x ↦ χ x - a) := by
  unfold defect nzCard
  congr 1
  ext x
  simp [sub_ne_zero]

lemma freq_add_defect {n : ℕ} [NeZero n] (χ : ZMod n → ZMod n) (a : ZMod n) :
    freq χ a + defect χ a = n := by
  simpa only [freq, defect, card_univ, ZMod.card] using
    (card_filter_add_card_filter_not (s := univ) (fun x ↦ χ x = a))

lemma center_unique {n : ℕ} [NeZero n] {χ : ZMod n → ZMod n} {K : ℕ}
    (hn : 2*K < n) {a b : ZMod n} (ha : defect χ a ≤ K) (hb : defect χ b ≤ K) : a = b := by
  by_contra hne
  have h : (univ.filter (fun x ↦ χ x ≠ a)) ∪ (univ.filter (fun x ↦ χ x ≠ b)) = univ := by
    ext x
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_contra! h
    exact hne (h.1.symm.trans h.2)
  have hcard := card_union_le (univ.filter (fun x ↦ χ x ≠ a)) (univ.filter (fun x ↦ χ x ≠ b))
  rw [h, card_univ, ZMod.card] at hcard
  change n ≤ defect χ a + defect χ b at hcard
  omega

private lemma exists_middle_subset {A : Type*} [Fintype A] [DecidableEq A]
    (w : A → ℕ) (n k : ℕ) (hk : 0 < k) (hkn : 3*k ≤ n)
    (hzero : ∑ a, w a = n) (hcap : ∀ a, w a ≤ n-k) :
    ∃ s : Finset A, k ≤ ∑ a ∈ s, w a ∧ (∑ a ∈ s, w a) ≤ n-k := by
  by_cases hlarge : ∃ a, k ≤ w a
  · obtain ⟨a, ha⟩ := hlarge
    exact ⟨{a}, by simpa using ha, by simpa using hcap a⟩
  · push Not at hlarge
    let cand := (univ : Finset A).powerset.filter fun s ↦ k ≤ ∑ a ∈ s, w a
    have hne : cand.Nonempty := ⟨univ, by simp [cand, hzero]; omega⟩
    obtain ⟨s, hs, hmin⟩ := cand.exists_min_image card hne
    have hlo : k ≤ ∑ a ∈ s, w a := (mem_filter.mp hs).2
    have hsne : s.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      simp [he] at hlo
      omega
    obtain ⟨a, ha⟩ := hsne
    have hsub : (∑ x ∈ s.erase a, w x) < k := by
      by_contra! hn
      have hmem : s.erase a ∈ cand := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hn⟩
      exact (not_lt_of_ge (hmin _ hmem)) (card_erase_lt_of_mem ha)
    refine ⟨s, hlo, ?_⟩
    have he := sum_erase_add s w ha
    have hw := hlarge a
    omega

private lemma two_pow_le_centralBinom (k : ℕ) : 2^k ≤ Nat.centralBinom k := by
  induction k with
  | zero => decide
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ, ← mul_assoc, mul_right_comm (k+1)]
    exact Nat.mul_le_mul (by omega) ih

private lemma choose_ge_two_pow {n b k : ℕ} (hb : b ≤ n) (hk : k ≤ b) (hk' : k ≤ n-b) :
    2^k ≤ n.choose b := by
  by_cases h : 2*b ≤ n
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans
      ((two_pow_le_centralBinom b).trans (Nat.choose_le_choose b h))
  · rw [← Nat.choose_symm hb]
    have h' : 2*(n-b) ≤ n := by omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hk').trans
      ((two_pow_le_centralBinom (n-b)).trans (Nat.choose_le_choose (n-b) h'))

private lemma preimage_card_eq_sum_freq {n : ℕ} [NeZero n] (χ : ZMod n → ZMod n)
    (s : Finset (ZMod n)) :
    (univ.filter (fun x ↦ χ x ∈ s)).card = ∑ a ∈ s, freq χ a := by
  refine (card_eq_sum_card_fiberwise (s := univ.filter (fun x ↦ χ x ∈ s))
    (f := χ) (t := s) (fun _ hx ↦ (mem_filter.mp hx).2)).trans ?_
  apply sum_congr rfl
  intro a ha
  unfold freq
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun h ↦ ⟨h.symm ▸ ha, h⟩⟩

lemma choose_le_orbit_of_subpalette {n : ℕ} [NeZero n] (χ : ZMod n → ZMod n)
    (s : Finset (ZMod n)) : n.choose (∑ a ∈ s, freq χ a) ≤ orbitCard n χ := by
  let f (η : ZMod n → ZMod n) : Finset (ZMod n) := univ.filter (fun x ↦ η x ∈ s)
  let b := ∑ a ∈ s, freq χ a
  let O := univ.image (fun σ : Equiv.Perm (ZMod n) ↦ χ ∘ σ)
  have hsurj : Set.SurjOn f (O : Set (ZMod n → ZMod n))
      (((univ : Finset (ZMod n)).powersetCard b) : Set (Finset (ZMod n))) := by
    intro u hu
    have hb : u.card = b := (mem_powersetCard.mp (mem_coe.mp hu)).2
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq u (f χ) (hb.trans (preimage_card_eq_sum_freq χ s).symm)
    refine ⟨χ ∘ σ, mem_coe.mpr (mem_image.mpr ⟨σ, mem_univ _, rfl⟩), ?_⟩
    ext x
    change x ∈ univ.filter (fun z ↦ χ (σ z) ∈ s) ↔ x ∈ u
    simp only [mem_filter, mem_univ, true_and]
    have he : σ x ∈ f χ ↔ x ∈ u := by
      rw [← hσ]
      exact mem_map' σ.toEmbedding
    simpa only [f, mem_filter, mem_univ, true_and] using he
  have h := card_le_card_of_surjOn f hsurj
  rw [card_powersetCard, card_univ, ZMod.card] at h
  exact h

/-- If no frequency occupies all but at most `n/10000` rows, its orbit has
entropy at least `1/20000` per row. -/
theorem orbit_ge_of_not_close {n : ℕ} [NeZero n] (χ : ZMod n → ZMod n)
    (hn : 5 ≤ n) (h : ¬ CloseToConstant (n/10000) χ) :
    Real.exp ((1 / 20000 : ℝ) * n) ≤ (orbitCard n χ : ℝ) := by
  let k := n / 10000 + 1
  have hfreq (a : ZMod n) : freq χ a ≤ n-k := by
    have hh : n / 10000 < defect χ a := lt_of_not_ge fun ha ↦ h ⟨a, ha⟩
    have hs := freq_add_defect χ a
    dsimp [k]
    omega
  have hk : 0 < k := by dsimp [k]; omega
  have hk' : 3*k ≤ n := by dsimp [k]; omega
  obtain ⟨s, h1, h2⟩ := exists_middle_subset (freq χ) n k hk hk' (sum_freq n χ) hfreq
  let b := ∑ a ∈ s, freq χ a
  have hbo : 2^k ≤ orbitCard n χ :=
    (choose_ge_two_pow (b := b) (by omega) h1 (by omega)).trans (choose_le_orbit_of_subpalette χ s)
  have hnR : (n : ℝ) ≤ 10000 * (k : ℝ) := by
    exact_mod_cast (show n ≤ 10000*k by dsimp [k]; omega)
  calc
    _ ≤ Real.exp ((k : ℝ) * (1 / 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (1 / 2 : ℝ))^k := by rw [Real.exp_nat_mul]
    _ ≤ (2 : ℝ)^k := by
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
      exact (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)
    _ ≤ _ := by exact_mod_cast hbo

end EMM

/- Removing the free choice of the center and bounding the remaining orbits. -/

namespace EMM

open Finset
open scoped BigOperators Classical

lemma defect_shift {n : ℕ} [NeZero n] (η : ZMod n → ZMod n) (a : ZMod n) :
    defect (fun x ↦ η x + a) a = nzCard η := by
  rw [defect_eq_nzCard]
  simp only [add_sub_cancel_right]

private noncomputable def chooseCenterEquiv {n K : ℕ} [NeZero n] (hn : 2*K < n) :
    {χ : ZMod n → ZMod n // CloseToConstant K χ} ≃
      ZMod n × {η : ZMod n → ZMod n // nzCard η ≤ K} where
  toFun χ := ⟨Classical.choose χ.prop, ⟨fun x ↦ χ.val x - Classical.choose χ.prop, by
    rw [← defect_eq_nzCard]
    exact Classical.choose_spec χ.prop⟩⟩
  invFun p := ⟨fun x ↦ p.2.val x + p.1, ⟨p.1, (defect_shift p.2.val p.1).trans_le p.2.prop⟩⟩
  left_inv χ := Subtype.ext (funext fun x ↦ sub_add_cancel _ _)
  right_inv := by
    rintro ⟨a, η⟩
    let ξ : ZMod n → ZMod n := fun x ↦ η.val x + a
    have ha : defect ξ a ≤ K := (defect_shift η.val a).trans_le η.prop
    have hchoose : Classical.choose (show CloseToConstant K ξ from ⟨a,ha⟩) = a :=
      center_unique hn (Classical.choose_spec (show CloseToConstant K ξ from ⟨a,ha⟩)) ha
    apply Prod.ext
    · exact hchoose
    · apply Subtype.ext
      funext x
      change η.val x + a - Classical.choose (show CloseToConstant K ξ from ⟨a,ha⟩) = η.val x
      rw [hchoose, add_sub_cancel_right]

noncomputable def centeredCube (n K : ℕ) [NeZero n] : ℝ :=
  ∑ χ ∈ univ.filter (CloseToConstant (n := n) K), (F_re n χ) ^ 3

lemma centeredCube_eq (n K : ℕ) [NeZero n] (hn : Odd n) (hK : 2*K < n) :
    centeredCube n K = (n : ℝ) * ∑ m ∈ range (K+1), cubeLayer n m := by
  have hf (χ : {χ : ZMod n → ZMod n // CloseToConstant K χ}) :
      F_re n χ.val = F_re n ((chooseCenterEquiv hK) χ).2.val := by
    unfold F_re
    congr 1
    have he := F_shift_inv hn ((chooseCenterEquiv hK) χ).2.val ((chooseCenterEquiv hK) χ).1
    have hv : (fun x ↦ ((chooseCenterEquiv hK) χ).2.val x + ((chooseCenterEquiv hK) χ).1) =
        χ.val := congrArg Subtype.val ((chooseCenterEquiv hK).left_inv χ)
    rwa [hv] at he
  have he := Fintype.sum_equiv (chooseCenterEquiv hK)
    (fun χ ↦ (F_re n χ.val)^3) (fun p ↦ (F_re n p.2.val)^3)
    (fun χ ↦ congrArg (fun x : ℝ ↦ x^3) (hf χ))
  rw [centeredCube, ← sum_subtype_eq_sum_filter, subtype_univ, he, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  congr 1
  rw [← subtype_univ (p := fun χ : ZMod n → ZMod n ↦ nzCard χ ≤ K),
    sum_subtype_eq_sum_filter (fun χ : ZMod n → ZMod n ↦ F_re n χ ^ 3)]
  let S : Finset (ZMod n → ZMod n) := univ.filter fun χ ↦ nzCard χ ≤ K
  have hm : ∀ χ ∈ S, nzCard χ ∈ range (K+1) := by
    intro χ hχ
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hχ).2)
  change (∑ χ ∈ S, F_re n χ ^ 3) = _
  rw [← sum_fiberwise_of_maps_to hm (fun χ ↦ F_re n χ ^ 3)]
  refine sum_congr rfl fun m hm ↦ ?_
  unfold cubeLayer layer
  congr 1
  ext χ
  simp only [S, mem_filter, mem_univ, true_and]
  have hl := Nat.lt_succ_iff.mp (mem_range.mp hm)
  exact ⟨And.right, fun hχ ↦ ⟨hχ ▸ hl, hχ⟩⟩

noncomputable def nondenseEnvelope (n : ℕ) : ℝ :=
  Real.exp (-(7 / 2 : ℝ) * n) + 150 * Real.exp (-(3 / 400000 : ℝ) * n)

theorem noncentered_cube_bound :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n →
      (∑ χ ∈ univ.filter (fun χ : ZMod n → ZMod n ↦ ¬ CloseToConstant (n/10000) χ),
        ‖F n χ‖ ^ 3) ≤ nondenseEnvelope n := by
  obtain ⟨N, hN⟩ := medium_entropy_sum_eventually
  refine ⟨max N 5, fun n _ hn ↦ ?_⟩
  let S := univ.filter (fun χ : ZMod n → ZMod n ↦ ¬ CloseToConstant (n/10000) χ)
  let P (χ : ZMod n → ZMod n) : Prop := Real.exp (10 * n) ≤ (orbitCard n χ : ℝ)
  have high : S.filter P ⊆ univ.filter P := by
    intro χ hχ
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hχ).2⟩
  have med : S.filter (fun χ ↦ ¬ P χ) ⊆ univ.filter (fun χ : ZMod n → ZMod n ↦
      Real.exp ((1 / 20000 : ℝ) * n) ≤ (orbitCard n χ : ℝ) ∧ (orbitCard n χ : ℝ) < Real.exp (10 * n)) := by
    intro χ hχ
    obtain ⟨hS, hl⟩ := mem_filter.mp hχ
    exact mem_filter.mpr ⟨mem_univ _, orbit_ge_of_not_close χ (by omega) (mem_filter.mp hS).2,
      lt_of_not_ge hl⟩
  change (∑ χ ∈ S, ‖F n χ‖ ^ 3) ≤ _
  rw [← sum_filter_add_sum_filter_not S P]
  apply add_le_add
  · exact (sum_le_sum_of_subset_of_nonneg high (fun _ _ _ ↦ by positivity)).trans (high_entropy_sum_le n)
  · exact (sum_le_sum_of_subset_of_nonneg med (fun _ _ _ ↦ by positivity)).trans (hN n (by omega))

end EMM

/- Approximation by the fixed-cutoff Fourier sum. -/

namespace EMM

open Finset Filter CyclicCompleteMapping
open scoped BigOperators Topology Classical

noncomputable def sparseEnvelope (M : ℕ) : ℝ :=
  10 * ((24 / 25 : ℝ)^(2*M+1) / (1 - 24/25))

lemma tendsto_sparseEnvelope : Tendsto sparseEnvelope atTop (𝓝 0) := by
  have hg : Tendsto (fun M : ℕ ↦ 2*M+1) atTop atTop :=
    tendsto_atTop_mono (fun M ↦ show M ≤ 2*M+1 by omega) tendsto_id
  have h : Tendsto (fun m : ℕ ↦ (24 / 25 : ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold sparseEnvelope
  simpa only [Function.comp_apply, zero_div, mul_zero] using
    (((h.comp hg).div_const (1 - 24/25 : ℝ)).const_mul 10)

lemma tendsto_nondenseEnvelope : Tendsto nondenseEnvelope atTop (𝓝 0) := by
  have h (a : ℝ) (ha : a < 0) :
      Tendsto (fun n : ℕ ↦ Real.exp (a * (n : ℝ))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg ha
  unfold nondenseEnvelope
  simpa only [mul_zero, add_zero] using
    (h (-(7/2)) (by norm_num)).add ((h (-(3/400000)) (by norm_num)).const_mul 150)

noncomputable def cyclicRatio (n : ℕ) : ℝ :=
  (Nat.card (Complete (ZMod n)) : ℝ) / factorialScale 2 n

lemma cubeLayer_abs_le {n m : ℕ} [NeZero n] (hn : Odd n) (hm : 0 < m)
    (hs : 10000 * m ≤ n) : |cubeLayer n m| ≤ 10 * (24 / 25 : ℝ)^m := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  simpa only [abs_pow, abs_F_re] using sparse_cube_layer_bound hn hm hs

lemma cyclicRatio_sub_major_le {n M : ℕ} [NeZero n] (hn : Odd n) (hM : 2*M ≤ n/10000)
    (hOut : (∑ χ ∈ univ.filter (fun χ : ZMod n → ZMod n ↦ ¬ CloseToConstant (n/10000) χ),
        ‖F n χ‖ ^ 3) ≤ nondenseEnvelope n) :
    |cyclicRatio n - majorSeq M n| ≤ sparseEnvelope M + nondenseEnvelope n := by
  let K := n / 10000
  let S := univ.filter (fun χ : ZMod n → ZMod n ↦ ¬ CloseToConstant K χ)
  let A := ∑ χ ∈ S, F_re n χ ^ 3
  have hn0 := NeZero.pos n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hk : 2*K < n := by dsimp [K]; omega
  have hsplit := sum_filter_add_sum_filter_not univ (CloseToConstant (n := n) K) (fun χ ↦ F_re n χ ^ 3)
  change centeredCube n K + A = ∑ χ : ZMod n → ZMod n, F_re n χ ^ 3 at hsplit
  have hm : majorSeq M n = ∑ m ∈ range (2*M+1), cubeLayer n m := by
    simp only [majorSeq, layerSeq, dif_neg (NeZero.ne n)]
  have hdiff : cyclicRatio n - majorSeq M n =
      (∑ m ∈ Ico (2*M+1) (K+1), cubeLayer n m) + (n : ℝ)⁻¹ * A := by
    rw [cyclicRatio, factorialScale, fourier_count_identity n, ← hsplit,
      centeredCube_eq n K hn hk, mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul, hm,
      sum_Ico_eq_sub _ (by dsimp [K]; omega)]
    ring
  have htail : |∑ m ∈ Ico (2*M+1) (K+1), cubeLayer n m| ≤ sparseEnvelope M := by
    calc
      _ ≤ ∑ m ∈ Ico (2*M+1) (K+1), |cubeLayer n m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Ico (2*M+1) (K+1), 10 * (24 / 25 : ℝ)^m := by
        apply sum_le_sum
        intro m hm
        obtain ⟨hlo, hhi⟩ := mem_Ico.mp hm
        exact cubeLayer_abs_le hn (by omega) (by dsimp [K] at hhi; omega)
      _ ≤ _ := by
        rw [← mul_sum, sparseEnvelope]
        exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) (by norm_num)
  have ha : |A| ≤ nondenseEnvelope n := by
    calc
      _ ≤ ∑ χ ∈ S, |F_re n χ ^ 3| := abs_sum_le_sum_abs _ _
      _ ≤ _ := by simpa only [abs_pow, abs_F_re] using hOut
  have hsmall : |(n : ℝ)⁻¹ * A| ≤ nondenseEnvelope n := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hi : (n : ℝ)⁻¹ ≤ 1 := by rw [inv_eq_one_div, div_le_one hnR]; exact h1
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR.le)]
    exact (mul_le_mul_of_nonneg_right hi (abs_nonneg A)).trans (by rwa [one_mul])
  rw [hdiff]
  exact (abs_add_le _ _).trans (add_le_add htail hsmall)

theorem cyclicRatio_tendsto :
    Tendsto cyclicRatio OddAtTop (𝓝 (Real.exp (-(1/2)))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := (Metric.tendsto_nhds.mp tendsto_exponentialPartial) (ε / 4) (by positivity)
  have hg := (Metric.tendsto_nhds.mp tendsto_sparseEnvelope) (ε / 4) (by positivity)
  obtain ⟨M, hM1, hM2⟩ := (hp.and hg).exists
  rw [Real.dist_eq] at hM1
  rw [Real.dist_eq, sub_zero] at hM2
  have hM2' := (le_abs_self _).trans_lt hM2
  have hf := ((Metric.tendsto_nhds.mp (tendsto_majorSeq M)) (ε / 4) (by positivity)).filter_mono
    (inf_le_left : OddAtTop ≤ atTop)
  have hb := ((Metric.tendsto_nhds.mp tendsto_nondenseEnvelope) (ε / 4) (by positivity)).filter_mono
    (inf_le_left : OddAtTop ≤ atTop)
  have hod : ∀ᶠ n : ℕ in OddAtTop, Odd n :=
    (eventually_principal.mpr (fun _ h ↦ h : ∀ n ∈ {n : ℕ | Odd n}, Odd n)).filter_mono inf_le_right
  obtain ⟨N, hN⟩ := noncentered_cube_bound
  filter_upwards [hf, hb, oddAtTop_pos, hod,
    (eventually_ge_atTop (max N (10000*(2*M)))).filter_mono (inf_le_left : OddAtTop ≤ atTop)] with n h1 h2 hn ho hn'
  let : NeZero n := ⟨hn.ne'⟩
  have hcut : 2*M ≤ n/10000 := by omega
  have hA := cyclicRatio_sub_major_le ho hcut (hN n (le_trans (le_max_left _ _) hn'))
  rw [Real.dist_eq, sub_zero] at h2
  have h2' := (le_abs_self _).trans_lt h2
  have hh : dist (cyclicRatio n) (majorSeq M n) ≤ sparseEnvelope M + nondenseEnvelope n := by
    rw [Real.dist_eq]
    exact hA
  calc
    _ ≤ dist (cyclicRatio n) (majorSeq M n) + dist (majorSeq M n) (Real.exp (-(1/2))) :=
      dist_triangle _ _ _
    _ ≤ dist (cyclicRatio n) (majorSeq M n) +
        (dist (majorSeq M n) (exponentialPartial M) + dist (exponentialPartial M) (Real.exp (-(1/2)))) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by
      rw [Real.dist_eq (exponentialPartial M)]
      linarith only [hh, h1, hM1, hM2', h2']

end EMM

theorem OMA.solution : OMA.R_LatinSquare_numTransversalsZn_R1_H1_R1.H1 := by
  exact CyclicCompleteMapping.target_iff_ratio.mpr EMM.cyclicRatio_tendsto
