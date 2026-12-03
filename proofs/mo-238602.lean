import OMAStatements.S_mo_238602

-- Problem: mo-238602
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Counterexample: amalgamate two copies of the sum-zero integer lattice
-- semidirect product by S₄, swapping the generators of the common ℤ².

namespace Mo238602

open Multiplicative

abbrev P := Equiv.Perm (Fin 4)

def lattice : AddSubgroup (Fin 4 → ℤ) where
  carrier := {z | ∑ i, z i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (∑ i, (a i + b i)) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  neg_mem' {a} ha := by
    change (∑ i, -a i) = 0
    rw [Finset.sum_neg_distrib, ha, neg_zero]

abbrev L := ↥lattice

def act (σ : P) (z : L) : L :=
  ⟨fun i => z.val (σ.symm i), (σ.symm.sum_comp z.val).trans z.property⟩

def action : P →* MulAut (Multiplicative L) where
  toFun σ :=
    { toFun := fun z => ofAdd (act σ z.toAdd)
      invFun := fun z => ofAdd (act σ.symm z.toAdd)
      left_inv := by intro z; change ofAdd (act σ.symm (act σ z.toAdd)) = z; ext i; simp [act]
      right_inv := by intro z; change ofAdd (act σ (act σ.symm z.toAdd)) = z; ext i; simp [act]
      map_mul' := by intros; rfl }
  map_one' := by ext z; rfl
  map_mul' := by intros; ext z; rfl

abbrev A := Multiplicative L ⋊[action] P

abbrev tr : Multiplicative L →* A := SemidirectProduct.inl
abbrev hol : P →* A := SemidirectProduct.inr

def root (i j : Fin 4) : L :=
  ⟨Pi.single i 1 - Pi.single j 1, by
    change (∑ k, ((Pi.single i 1 - Pi.single j 1 : Fin 4 → ℤ) k)) = 0
    simp [Finset.sum_sub_distrib]⟩

lemma root_apply (i j k : Fin 4) :
    (root i j).val k = (if i = k then 1 else 0) - (if j = k then 1 else 0) := by
  simp [root, Pi.single_apply, eq_comm]

lemma act_root (σ : P) (i j : Fin 4) : act σ (root i j) = root (σ i) (σ j) := by
  apply Subtype.ext
  funext k
  change (root i j).val (σ.symm k) = (root (σ i) (σ j)).val k
  simp [root_apply, Equiv.eq_symm_apply]

lemma root_triangle (i j k : Fin 4) : root i j + root j k = root i k := by
  apply Subtype.ext
  funext x
  change (root i j).val x + (root j k).val x = (root i k).val x
  simp only [root_apply]
  ring

lemma lattice_decomp (z : L) : (∑ i, z.val i • root i 0) = z := by
  apply Subtype.ext
  funext k
  change lattice.subtype (∑ i, z.val i • root i 0) k = z.val k
  rw [map_sum]
  change (∑ i, lattice.subtype (z.val i • root i 0)) k = z.val k
  simp only [Finset.sum_apply, map_zsmul, zsmul_eq_mul]
  change (∑ i, z.val i * (root i 0).val k) = z.val k
  simp only [root_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel]
  have hz : (∑ i, z.val i) = 0 := z.property
  simp [hz]

lemma lattice_span (K : Subgroup (Multiplicative L))
    (h : ∀ i, ofAdd (root i 0) ∈ K) (z : L) : ofAdd z ∈ K := by
  rw [← lattice_decomp z, ofAdd_sum]
  apply Subgroup.prod_mem
  intro i _
  rw [ofAdd_zsmul]
  exact K.zpow_mem (h i) _

lemma Afg : Group.FG A := by
  let S : Set A := Set.range (fun i => tr (ofAdd (root i 0))) ∪ Set.range hol
  refine Group.fg_iff.mpr ⟨S, eq_top_iff.mpr ?_, (Set.finite_range _).union (Set.finite_range _)⟩
  intro a _
  rw [← SemidirectProduct.inl_left_mul_inr_right a]
  apply Subgroup.mul_mem
  · exact lattice_span ((Subgroup.closure S).comap tr)
      (fun i => Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)) a.left.toAdd
  · exact Subgroup.subset_closure (Or.inr ⟨a.right, rfl⟩)

lemma Abvirt : ∃ H : Subgroup A, H.FiniteIndex ∧ Group.IsNilpotent H := by
  refine ⟨tr.range, ?_, ?_⟩
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  · exact Group.nilpotent_of_surjective tr.rangeRestrict tr.rangeRestrict_surjective

lemma tr_act (σ : P) (z : L) :
    tr (ofAdd (act σ z)) = hol σ * tr (ofAdd z) * (hol σ)⁻¹ := by
  rw [← map_inv]
  exact SemidirectProduct.inl_aut σ (ofAdd z)

lemma tr_semiconj (σ : P) (z : L) :
    SemiconjBy (hol σ) (tr (ofAdd z)) (tr (ofAdd (act σ z))) := by
  change _ = tr (ofAdd (act σ z)) * hol σ
  rw [tr_act, inv_mul_cancel_right]

lemma fixed_comm {σ : P} {z : L} (h : act σ z = z) : Commute (hol σ) (tr (ofAdd z)) := by
  change SemiconjBy (hol σ) (tr (ofAdd z)) (tr (ofAdd z))
  simpa only [h] using tr_semiconj σ z

def vec (i : Fin 4) : L := root i 0 + root i 1

def t : P := Equiv.swap 0 1

def s : P := Equiv.swap 2 3

lemma act_add (σ : P) (u v : L) : act σ (u + v) = act σ u + act σ v := rfl

lemma t_vec (i : Fin 4) (h0 : i ≠ 0) (h1 : i ≠ 1) : act t (vec i) = vec i := by
  have hi : t i = i := Equiv.swap_apply_of_ne_of_ne h0 h1
  simp only [vec, act_add, act_root, hi]
  change root i (Equiv.swap 0 1 0) + root i (Equiv.swap 0 1 1) = _
  simp [add_comm]

lemma s_vec : act s (vec 3) = vec 2 := by
  have hs0 : s 0 = 0 := by decide
  have hs1 : s 1 = 1 := by decide
  have hs3 : s 3 = 2 := by decide
  simp [vec, act_add, act_root, hs0, hs1, hs3]

lemma t_sq : t ^ 2 = 1 := by simp [t, pow_two]

def x : A := tr (ofAdd ((2 : ℤ) • vec 3))

def y : A := tr (ofAdd (vec 2)) * hol t

lemma y_comm : Commute (tr (ofAdd (vec 2))) (hol t) :=
  (fixed_comm (t_vec 2 (by decide) (by decide))).symm

lemma xy_comm : Commute x y := by
  apply Commute.mul_right
  · exact (Commute.all _ _).map tr
  · rw [x, ofAdd_zsmul, map_zpow]
    exact (fixed_comm (t_vec 3 (by decide) (by decide))).symm.zpow_left _

lemma y_sq : y ^ 2 = tr (ofAdd ((2 : ℤ) • vec 2)) := by
  rw [y, y_comm.mul_pow, ← map_pow tr, ← map_pow hol, t_sq, map_one, mul_one, ofAdd_zsmul]
  rfl

lemma semiconj_xy : SemiconjBy (hol s) x (y ^ 2) := by
  simpa only [s_vec, x, y_sq, ofAdd_zsmul, map_zpow] using
    (tr_semiconj s (vec 3)).zpow_right 2

abbrev C := Multiplicative ℤ × Multiplicative ℤ

def edge : C →* A where
  toFun c := x ^ c.1.toAdd * y ^ c.2.toAdd
  map_one' := by change x ^ (0 : ℤ) * y ^ (0 : ℤ) = 1; simp
  map_mul' a b := by
    change x ^ (a.1.toAdd + b.1.toAdd) * y ^ (a.2.toAdd + b.2.toAdd) = _
    rw [zpow_add, zpow_add]
    exact ((xy_comm.symm.zpow_zpow a.2.toAdd b.1.toAdd).mul_mul_mul_comm _ _).symm

lemma edge_parts (c : C) : edge c =
    tr (ofAdd ((c.1.toAdd * 2) • vec 3 + c.2.toAdd • vec 2)) * hol (t ^ c.2.toAdd) := by
  change x ^ c.1.toAdd * y ^ c.2.toAdd = _
  simp only [x, y, y_comm.mul_zpow, ← map_zpow tr, ← map_zpow hol, ← ofAdd_zsmul,
    smul_smul, ← mul_assoc, ← map_mul tr, ← ofAdd_add]

lemma edge_left (c : C) (i : Fin 4) : (edge c).left.toAdd.val i =
    c.1.toAdd * 2 * (vec 3).val i + c.2.toAdd * (vec 2).val i := by
  rw [edge_parts, ← SemidirectProduct.mk_eq_inl_mul_inr]
  rfl

lemma edge_left_injective : Function.Injective (fun c : C => (edge c).left) := by
  intro a b h
  have h2 := congrArg (fun z : Multiplicative L => z.toAdd.val 2) h
  have h3 := congrArg (fun z : Multiplicative L => z.toAdd.val 3) h
  change (edge a).left.toAdd.val 2 = (edge b).left.toAdd.val 2 at h2
  change (edge a).left.toAdd.val 3 = (edge b).left.toAdd.val 3 at h3
  have v22 : (vec 2).val 2 = 2 := by decide
  have v23 : (vec 2).val 3 = 0 := by decide
  have v32 : (vec 3).val 2 = 0 := by decide
  have v33 : (vec 3).val 3 = 2 := by decide
  simp only [edge_left, v22, v23, v32, v33, mul_zero, zero_add, add_zero] at h2 h3
  exact Prod.ext (toAdd.injective (by omega)) (toAdd.injective (by omega))

lemma edge_injective : Function.Injective edge := fun _ _ h =>
  edge_left_injective (congrArg SemidirectProduct.left h)

lemma edge_proper : edge.range ≠ ⊤ := by
  intro h
  have hs : hol s ∈ edge.range := h.symm ▸ Subgroup.mem_top _
  obtain ⟨c, hc⟩ := hs
  have hc' : c = 1 := edge_left_injective (by
    change (edge c).left = (edge 1).left
    rw [hc, map_one]
    rfl)
  have heq : (1 : A) = hol s := by simpa only [hc', map_one] using hc
  exact (by decide : ¬ ((1 : P) 2 = s 2)) (congrArg (fun a : A => a.right 2) heq)

lemma root_self (i : Fin 4) : root i i = 0 := by
  apply Subtype.ext
  simp [root]

lemma odd_orders {F : Type*} [Group F] [Finite F] {a b : F}
    (ha : orderOf a = orderOf (b ^ 2)) (hb : orderOf b = orderOf (a ^ 2)) :
    Odd (orderOf a) ∧ Odd (orderOf b) := by
  have h₁ : orderOf a ∣ orderOf b := ha ▸ orderOf_pow_dvd (x := b) 2
  have h₂ : orderOf b ∣ orderOf a := hb ▸ orderOf_pow_dvd (x := a) 2
  have he := Nat.dvd_antisymm h₁ h₂
  rw [← he]
  suffices h : Odd (orderOf a) from ⟨h, h⟩
  apply Nat.odd_iff.mpr
  by_contra h
  have hd : 2 ∣ orderOf a := by omega
  rw [orderOf_pow_of_dvd (by decide) hd, ← he] at hb
  have hp := orderOf_pos a
  omega

-- The image of the translation lattice contains the distinguished transposition,
-- so it contains all permutations and their actions on the lattice become trivial.
lemma odd_y_trivial {F : Type*} [Group F] (f : A →* F)
    (hodd : Odd (orderOf (f y))) (a : A) : f a = 1 := by
  let g : Multiplicative L →* F := f.comp tr
  let j : P →* F := f.comp hol
  have ht2 : j t ^ 2 = 1 := by rw [← map_pow, t_sq, map_one]
  have ht : j t ∈ g.range := by
    let n := orderOf (f y)
    have hn : Odd n := hodd
    have htn : j t ^ n = j t := by
      obtain ⟨k, hk⟩ := hn
      rw [hk, pow_succ, pow_mul, ht2, one_pow, one_mul]
    have hc : Commute (g (ofAdd (vec 2))) (j t) := y_comm.map f
    have hy : f y = g (ofAdd (vec 2)) * j t := map_mul f _ _
    have h : f y ^ n = 1 := pow_orderOf_eq_one _
    rw [hy, hc.mul_pow, htn] at h
    refine ⟨((ofAdd (vec 2)) ^ n)⁻¹, ?_⟩
    rw [map_inv, map_pow]
    exact inv_eq_of_mul_eq_one_right h
  have hperm (σ : P) : j σ ∈ g.range := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => rw [map_one]; exact g.range.one_mem
    | swap_mul σ i k hik ih =>
      rw [map_mul]
      apply g.range.mul_mem _ ih
      obtain ⟨π, hπ⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap (by decide : (0 : Fin 4) ≠ 1) hik)
      obtain ⟨u, hu⟩ := ht
      refine ⟨ofAdd (act π u.toAdd), ?_⟩
      change f (tr (ofAdd (act π u.toAdd))) = j (Equiv.swap i k)
      rw [tr_act, map_mul, map_mul, map_inv]
      change j π * g u * (j π)⁻¹ = j (Equiv.swap i k)
      rw [hu, ← map_inv, ← map_mul, ← map_mul]
      exact congrArg j hπ
  have hact (σ : P) (z : L) : g (ofAdd (act σ z)) = g (ofAdd z) := by
    obtain ⟨u, hu⟩ := hperm σ
    change f (tr (ofAdd (act σ z))) = f (tr (ofAdd z))
    rw [tr_act, map_mul, map_mul, map_inv]
    change j σ * g (ofAdd z) * (j σ)⁻¹ = g (ofAdd z)
    rw [← hu, ← map_inv, ← map_mul, ← map_mul, mul_comm u _, mul_inv_cancel_right]
  have hroot (i : Fin 4) : g (ofAdd (root i 0)) = 1 := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [root_self]
      exact map_one g
    have hthird : ∀ i : Fin 4, i ≠ 0 → ∃ k : Fin 4, k ≠ i ∧ k ≠ 0 := by decide
    obtain ⟨k, hki, hk0⟩ := hthird i hi
    have h := hact (Equiv.swap i 0) (root k i)
    rw [act_root, Equiv.swap_apply_of_ne_of_ne hki hk0, Equiv.swap_apply_left] at h
    have hmul : g (ofAdd (root k i)) * g (ofAdd (root i 0)) = g (ofAdd (root k i)) := by
      rwa [← map_mul, ← ofAdd_add, root_triangle]
    exact mul_left_cancel (hmul.trans (mul_one _).symm)
  have hg (z : Multiplicative L) : g z = 1 := lattice_span g.ker hroot z.toAdd
  obtain ⟨u, hu⟩ := hperm a.right
  rw [← SemidirectProduct.inl_left_mul_inr_right a, map_mul]
  change g a.left * j a.right = 1
  rw [← hu, hg, hg, mul_one]


open Monoid.PushoutI

abbrev flip : C ≃* C := MulEquiv.prodComm

def diagram (i : Fin 2) : C →* A := if i = 0 then edge else edge.comp flip.toMonoidHom

lemma diagram_injective (i : Fin 2) : Function.Injective (diagram i) := by
  by_cases h : i = 0
  · simpa only [diagram, if_pos h] using edge_injective
  · rw [diagram, if_neg h]
    intro a b hab
    exact flip.injective (edge_injective hab)

lemma diagram_proper (i : Fin 2) : (diagram i).range ≠ ⊤ := by
  by_cases h : i = 0
  · simpa only [diagram, if_pos h] using edge_proper
  · rw [diagram, if_neg h, MonoidHom.range_comp,
      MonoidHom.range_eq_top_of_surjective _ flip.surjective, ← MonoidHom.range_eq_map]
    exact edge_proper

abbrev D := Monoid.PushoutI (G := fun _ : Fin 2 => A) diagram

abbrev incl (i : Fin 2) : A →* D :=
  Monoid.PushoutI.of (G := fun _ : Fin 2 => A) (φ := diagram) i

lemma edge_leftGen : edge (ofAdd 1, ofAdd 0) = x := by
  change x ^ (1 : ℤ) * y ^ (0 : ℤ) = x
  simp

lemma edge_rightGen : edge (ofAdd 0, ofAdd 1) = y := by
  change x ^ (0 : ℤ) * y ^ (1 : ℤ) = y
  simp

lemma incl_agree (c : C) : incl 0 (diagram 0 c) = incl 1 (diagram 1 c) :=
  (of_apply_eq_base diagram 0 c).trans (of_apply_eq_base diagram 1 c).symm

lemma incl_xy : incl 0 x = incl 1 y := by
  have h := incl_agree (ofAdd 1, ofAdd 0)
  change incl 0 (edge (ofAdd 1, ofAdd 0)) = incl 1 (edge (ofAdd 0, ofAdd 1)) at h
  simpa only [edge_leftGen, edge_rightGen] using h

lemma incl_yx : incl 0 y = incl 1 x := by
  have h := incl_agree (ofAdd 0, ofAdd 1)
  change incl 0 (edge (ofAdd 0, ofAdd 1)) = incl 1 (edge (ofAdd 1, ofAdd 0)) at h
  simpa only [edge_leftGen, edge_rightGen] using h

-- The two edge identifications force opposite squaring relations on orders.
lemma finite_hom_trivial {F : Type*} [Group F] [Finite F] (f : D →* F) (d : D) : f d = 1 := by
  let f₀ : A →* F := f.comp (incl 0)
  let f₁ : A →* F := f.comp (incl 1)
  have hx : f₀ x = f₁ y := congrArg f incl_xy
  have hy : f₀ y = f₁ x := congrArg f incl_yx
  have h₀ : orderOf (f₀ x) = orderOf (f₀ y ^ 2) := by
    simpa only [map_pow] using SemiconjBy.orderOf_eq _ (semiconj_xy.map f₀)
  have h₁ : orderOf (f₀ y) = orderOf (f₀ x ^ 2) := by
    simpa only [map_pow, ← hx, ← hy] using SemiconjBy.orderOf_eq _ (semiconj_xy.map f₁)
  obtain ⟨hox, hoy⟩ := odd_orders h₀ h₁
  have hf (i : Fin 2) (a : A) : f (incl i a) = 1 := by
    fin_cases i
    · exact odd_y_trivial f₀ hoy a
    · exact odd_y_trivial f₁ (hx ▸ hox) a
  induction d using Monoid.PushoutI.induction_on with
  | of i a => exact hf i a
  | base c => rw [← of_apply_eq_base diagram 0 c]; exact hf 0 _
  | mul u v hu hv => simp [hu, hv]

lemma finiteIndex_top (H : Subgroup D) [H.FiniteIndex] : H = ⊤ := by
  let q := QuotientGroup.mk' H.normalCore
  have hq : q = 1 := MonoidHom.ext (finite_hom_trivial q)
  have hcore : H.normalCore = ⊤ :=
    (QuotientGroup.ker_mk' _).symm.trans (MonoidHom.ker_eq_top_iff.mpr hq)
  exact top_unique (hcore ▸ H.normalCore_le)

end Mo238602

open Mo238602 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238602.main) := by
  intro h
  obtain ⟨H, hfinite, hindex⟩ := h (fun _ : Fin 2 => A) C diagram
    diagram_injective diagram_proper (fun _ => Afg) (fun _ => Abvirt)
  have ht : H = ⊤ := @finiteIndex_top H hfinite
  simp [ht] at hindex
