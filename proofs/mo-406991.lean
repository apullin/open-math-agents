import OMAStatements.S_mo_406991
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Problem: mo-406991
-- Credit: @apullin
-- The rows and shell data are those in the statement, based on
-- Höhn and Mason, arXiv:1505.06420, Table 1.
open OMA.S_mo_406991 MulAction Function
open scoped BigOperators
noncomputable section
namespace RigidProof

lemma ord_inj : Injective orders := by
  have h : ∀ i j : Fin 17, orders i = orders j → i = j := by decide +kernel
  exact fun _ _ => h _ _

lemma point_ne (j : Fin 17) : point j ≠ 0 := by
  have h : ∀ i : Fin 17, point i 23 ≠ 0 := by decide +kernel
  exact fun e => h j (congrFun e 23)

def ix (i : Fin 6) : Fin 17 := ⟨i.val, by omega⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma small : ∀ i : Fin 6, Short (Q (point (ix i))) := by
  unfold Short
  decide +kernel

lemma mass : ∑ i : Fin 6, 8315553613086720000 / orders (ix i) = 39462040800 := by
  decide +kernel

set_option maxRecDepth 4000 in
lemma rows : ∀ r ∈ entries, Short (8 * r.a) ∨
    (r.rk = 2 ∧ r.idx = 1 ∧ (2 * r.b = -r.a ∨ r.b = 0)) := by
  unfold Short
  decide +kernel

lemma realPoint {H : Subgroup Co} {x : V} (hx : x ≠ 0) (hf : fixed H x) :
    HasPoint H := by
  refine ⟨fun i => (x i : ℝ), ?_, ?_⟩
  · intro e
    apply hx
    funext i
    simpa using congrFun e i
  intro g hg
  have ed : (∑ i : I, x i • (Pi.single i 1 : V)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have eg := congrArg g.val ed
  rw [map_sum, show g.val x = x from hf g hg] at eg
  funext j
  have ej := congrFun eg j
  simp only [Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul] at ej
  unfold onReal
  change (∑ i : I, (x i : ℝ) * ↑(g.val (Pi.single i 1) j)) = (x j : ℝ)
  exact_mod_cast ej

lemma integralPoint [Finite Co] {H : Subgroup Co} (hp : HasPoint H) :
    ∃ x : V, x ≠ 0 ∧ fixed H x := by
  classical
  letI := Fintype.ofFinite H
  obtain ⟨x, hx, hf⟩ := hp
  by_contra hn
  have van (i : I) : (∑ h : H, (h.val • (Pi.single i 1 : V))) = 0 := by
    by_contra hne
    apply hn
    refine ⟨_, hne, ?_⟩
    intro g hg
    change g.val _ = _
    rw [map_sum]
    exact Equiv.sum_comp (Equiv.mulLeft (⟨g,hg⟩ : H))
      (fun h : H => h.val • (Pi.single i 1 : V))
  apply hx
  funext j
  have eq : (∑ h : H, onReal h.val x j) = 0 := by
    unfold onReal
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have h := congrFun (van i) j
    rw [Finset.sum_apply] at h
    rw [← Finset.mul_sum, ← Int.cast_sum, h]
    simp
  simp only [fun h : H => hf h.val h.property, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast Fintype.card_pos.ne')

lemma conj_order (D : LeechData) {H : Subgroup Co} {j : Fin 17}
    (hc : Conjugate H (spot j)) : Nat.card H = orders j := by
  obtain ⟨g, rfl⟩ := hc
  exact (Nat.card_congr ((spot j).equivMapOfInjective
    (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv).symm.trans (D.2.2.1 j)

lemma conj_stab (g : Co) (j : Fin 17) :
    Conjugate (stabilizer Co (g • point j)) (spot j) :=
  ⟨g, stabilizer_smul_eq_stabilizer_map_conj g (point j)⟩

lemma orbitSize (D : LeechData) (j : Fin 17) :
    Nat.card (orbit Co (point j)) = 8315553613086720000 / orders j := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer Co (point j)), ← Subgroup.index_eq_card]
  change (spot j).index = _
  have h := (spot j).card_mul_index
  rw [D.2.2.1, D.1, Nat.mul_comm] at h
  apply Nat.eq_div_of_mul_eq_left _ h
  intro e
  rw [e, Nat.mul_zero] at h
  contradiction

lemma cover [Finite Co] (D : LeechData) (x : V) (hx : Short (Q x)) :
    ∃ (j : Fin 17) (g : Co), g • point j = x := by
  let A (i : Fin 6) := ↥(orbit Co (point (ix i)))
  let S := {v : V // Short (Q v)}
  haveI : Finite S := Nat.finite_of_card_ne_zero (by rw [D.2.1]; decide)
  haveI : ∀ i, Finite (A i) := fun i =>
    Finite.of_equiv _ (orbitEquivQuotientStabilizer Co (point (ix i))).symm
  let f : (Σ i, A i) → S := fun p => ⟨p.2.val, by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp p.2.property
    rw [← hg, show Q (g • point (ix p.1)) = Q (point (ix p.1)) from g.property _]
    exact small p.1⟩
  have card : Nat.card (Σ i, A i) = Nat.card S := by
    change _ = Nat.card {v : V // Short (Q v)}
    rw [Nat.card_sigma, D.2.1, ← mass]
    exact Finset.sum_congr rfl fun i _ => orbitSize D (ix i)
  have key (i : Fin 6) (a : A i) :
      Nat.card (stabilizer Co a.val) = orders (ix i) := by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp a.property
    rw [← hg]
    exact conj_order D (conj_stab g _)
  have inj : Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    have eq : a.val = b.val := congrArg Subtype.val e
    have ij : i = j := by
      have h : orders (ix i) = orders (ix j) := by rw [← key i a, ← key j b, eq]
      exact Fin.ext (congrArg (fun k : Fin 17 => k.val) (ord_inj h))
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext eq)
  obtain ⟨⟨i,a⟩, ha⟩ := ((Nat.bijective_iff_injective_and_card f).2 ⟨inj,card⟩).2 ⟨x,hx⟩
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp a.property
  exact ⟨ix i, g, hg.trans (congrArg Subtype.val ha)⟩

lemma line (D : LeechData) (g : Co) (j : Fin 17) (x : V)
    (h : fixed (stabilizer Co (g • point j)) x) :
    ∃ a : ℤ, x = a • (g • point j) := by
  have h' : fixed (spot j) (g⁻¹ • x) := by
    intro k hk
    rw [stabilizer_smul_eq_stabilizer_map_conj] at h
    have eq : (g * k * g⁻¹) • x = x := h _ ⟨k,hk,rfl⟩
    rw [mul_smul, mul_smul] at eq
    exact smul_left_cancel g (eq.trans (smul_inv_smul g x).symm)
  obtain ⟨a, ha⟩ := D.2.2.2.1 j _ h'
  refine ⟨a, (inv_smul_eq_iff.mp ha).trans ?_⟩
  exact g.val.map_smul a (point j)

lemma rigidStab [Finite Co] (D : LeechData) (g : Co) (j : Fin 17) :
    Rigid (stabilizer Co (g • point j)) := by
  have ne : g • point j ≠ (0 : V) := by
    intro e
    exact point_ne j (g.val.injective (e.trans (map_zero g.val).symm))
  refine ⟨realPoint ne (fun _ hk => mem_stabilizer_iff.mp hk), ?_⟩
  intro K hK hp
  obtain ⟨x,hx,hf⟩ := integralPoint hp
  obtain ⟨a, ha⟩ := line D g j x (fun k hk => hf k (hK hk))
  have nz : a ≠ 0 := fun e => hx (by rw [ha, e, zero_smul])
  refine le_antisymm hK ?_
  intro k hk
  rw [mem_stabilizer_iff, ← smul_right_inj nz]
  have e := hf k hk
  rw [ha] at e
  exact (k.val.map_smul a (g • point j)).symm.trans e

lemma rigid_eq {H : Subgroup Co} (hr : Rigid H) {x : V} (hx : x ≠ 0)
    (hf : fixed H x) : H = stabilizer Co x :=
  hr.2 _ (fun k hk => mem_stabilizer_iff.mpr (hf k hk))
    (realPoint hx (fun _ hk => mem_stabilizer_iff.mp hk))

-- Reflect across the first basis vector when the binary isometries extend.
lemma reflect {r : Row} {x y : V} (full : FullBinary r x y)
    (cond : 2 * r.b = -r.a ∨ r.b = 0) :
    ∃ g : Co, g • x = x ∧ ∃ t : ℤ, g • y = t • x + (-1 : ℤ) • y := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, r.a * t = 2 * r.b := by
    rcases cond with h | h
    · exact ⟨-1, by linarith⟩
    · exact ⟨0, by rw [h]; ring⟩
  have iso : ∀ m n : ℤ, r.form (1*m + t*n) (0*m + -1*n) = r.form m n := by
    intro m n
    unfold Row.form
    rw [← ht]
    ring
  obtain ⟨g, e, f⟩ := full 1 t 0 (-1) (Or.inr (by ring)) iso
  exact ⟨g, by simpa using e, t, f⟩

lemma noBinary {H : Subgroup Co} (hr : Rigid H) {r : Row} {x y : V}
    (fx : fixed H x) (fy : fixed H y)
    (ind : ∀ m n : ℤ, m • x + n • y = 0 → m = 0 ∧ n = 0)
    (full : FullBinary r x y) (cond : 2 * r.b = -r.a ∨ r.b = 0) : False := by
  have nx : x ≠ 0 := by
    intro e
    exact one_ne_zero (ind 1 0 (by simp [e])).1
  obtain ⟨g,hg,t,ht⟩ := reflect full cond
  have mem : g ∈ H := by rw [rigid_eq hr nx fx, mem_stabilizer_iff]; exact hg
  rw [fy g mem] at ht
  have hz : t • x + (-2 : ℤ) • y = 0 := by
    funext i
    have hi := congrFun ht i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  have := (ind _ _ hz).2
  contradiction

lemma classify [Finite Co] (D : LeechData) {H : Subgroup Co} (hr : Rigid H) :
    ∃ j : Fin 17, Conjugate H (spot j) := by
  rcases D.2.2.2.2 H (integralPoint hr.1) with ⟨j,g,h⟩ | ⟨r,mem,x,y,fx,fy,ind,q,ext⟩
  · have fx : fixed H (g • point j) := (h _).2 ⟨1, (one_smul _ _).symm⟩
    have nx : g • point j ≠ (0 : V) := fun e =>
      point_ne j (g.val.injective (e.trans (map_zero g.val).symm))
    rw [rigid_eq hr nx fx]
    exact ⟨j, conj_stab g j⟩
  rcases rows r mem with hs | ⟨rk,idx,cond⟩
  · have eq : Q x = 8 * r.a := by simpa [Row.form] using q 1 0
    have nx : x ≠ 0 := by
      intro e
      exact one_ne_zero (ind 1 0 (by simp [e])).1
    obtain ⟨j,g,hg⟩ := cover D x (eq.symm ▸ hs)
    rw [rigid_eq hr nx fx, ← hg]
    exact ⟨j, conj_stab g j⟩
  exact (noBinary hr fx fy ind (ext rk idx) cond).elim

end RigidProof

open RigidProof

theorem OMA.solution : type_of% @OMA.S_mo_406991.main := by
  intro D
  haveI : Finite Co := Nat.finite_of_card_ne_zero (by rw [D.1]; decide)
  constructor
  · intro j
    simpa only [one_smul, spot] using rigidStab D 1 j
  intro H
  constructor
  · intro hr
    obtain ⟨j,hj⟩ := classify D hr
    exact ⟨j,hj,fun k hk => ord_inj ((conj_order D hk).symm.trans (conj_order D hj))⟩
  · rintro ⟨j,⟨g,hg⟩,_⟩
    rw [hg]
    simpa only [spot, stabilizer_smul_eq_stabilizer_map_conj] using rigidStab D g j

end
