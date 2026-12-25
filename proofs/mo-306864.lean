import OMAStatements.S_mo_306864

-- Problem: mo-306864
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_306864 Pell

namespace Polar

variable {d : ℤ}

def unitMap : Solution₁ d →* (Zsqrtd d)ˣ := Unitary.toUnits

lemma unit_norm (u : (Zsqrtd d)ˣ) : u.val.norm = 1 ∨ u.val.norm = -1 :=
  Int.isUnit_iff.mp ((Zsqrtd.isUnit_iff_norm_isUnit _).mp u.isUnit)

lemma pell_norm (a : Solution₁ d) : (unitMap a).val.norm = 1 :=
  Zsqrtd.norm_eq_one_iff_mem_unitary.mpr a.property

lemma neg_norm_iff : NegPell d ↔ ∃ u : (Zsqrtd d)ˣ, u.val.norm = -1 := by
  constructor
  · rintro ⟨x,y,h⟩
    let z : Zsqrtd d := ⟨x,y⟩
    have hz : z.norm = -1 := by
      change x * x - d * y * y = -1
      linarith
    have hu := (Zsqrtd.isUnit_iff_norm_isUnit z).mpr (Int.isUnit_iff.mpr (Or.inr hz))
    exact ⟨hu.unit, hz⟩
  · rintro ⟨u,h⟩
    refine ⟨u.val.re,u.val.im,?_⟩
    rw [Zsqrtd.norm_def] at h
    linarith

lemma real_pos_iff (hd : 0 < d) (u : (Zsqrtd d)ˣ) :
    IsTotPos u ↔ 0 < u.val.re ∧ u.val.norm = 1 := by
  have prod : ((u.val.re : ℝ) + u.val.im * Real.sqrt d) *
      (u.val.re - u.val.im * Real.sqrt d) = (u.val.norm : ℝ) := by
    rw [Zsqrtd.norm_def, ← sq_sub_sq, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  constructor
  · rintro ⟨h,k⟩
    have hn := mul_pos h k
    rw [prod] at hn
    have hr : (0 : ℝ) < u.val.re := by linarith
    exact ⟨by exact_mod_cast hr, (unit_norm u).resolve_right (by intro e; rw [e] at hn; norm_num at hn)⟩
  · rintro ⟨hx,hn⟩
    have hr : (0 : ℝ) < u.val.re := by exact_mod_cast hx
    rw [hn, Int.cast_one] at prod
    rcases mul_pos_iff.mp (prod.symm ▸ zero_lt_one : (0 : ℝ) < _) with h|h
    · exact h
    · linarith [h.1,h.2]

variable {a : Solution₁ d}

-- Keep the square root in the norm-one group so its norm is known later.
lemma split_power (ha : IsFundamental a) (u : (Zsqrtd d)ˣ) (hu : IsTotPos u) :
    ∃ b : Solution₁ d, u = unitMap b ^ 2 ∨ u = unitMap b ^ 2 * unitMap a := by
  obtain ⟨hx,hn⟩ := (real_pos_iff ha.d_pos u).mp hu
  let c : Solution₁ d := ⟨u.val, Zsqrtd.norm_eq_one_iff_mem_unitary.mp hn⟩
  have hc : unitMap c = u := Units.ext rfl
  change 0 < c.x at hx
  obtain ⟨n,hn | hn⟩ := ha.eq_zpow_or_neg_zpow c
  · rw [← hc, hn]
    obtain ⟨k,hk | hk⟩ := Int.even_or_odd' n
    · refine ⟨a ^ k, Or.inl ?_⟩
      rw [hk, two_mul, zpow_add, map_mul, sq]
    · refine ⟨a ^ k, Or.inr ?_⟩
      rw [hk, zpow_add, zpow_one, two_mul, zpow_add, map_mul, map_mul, sq]
  · rw [hn, Solution₁.x_neg] at hx
    linarith [Solution₁.x_zpow_pos ha.x_pos n]

lemma norm_of_sq_eq (hd : ¬ IsSquare d) {x y : Zsqrtd d} (h : x ^ 2 = y ^ 2) :
    x.norm = y.norm := by
  have h0 := Zsqrtd.norm_eq_zero (d := d) (fun n e => hd ⟨n,e⟩)
  letI : NoZeroDivisors (Zsqrtd d) := ⟨by
    intro b c hbc
    rw [← h0, Zsqrtd.norm_mul, mul_eq_zero, h0, h0] at hbc
    exact hbc⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl|e
  · rfl
  · rw [e, Zsqrtd.norm_neg]

-- A norm minus one unit squared cannot be an even power of the generator.
lemma neg_square (ha : IsFundamental a) (h : NegPell d) :
    ∃ w : (Zsqrtd d)ˣ, unitMap a = w ^ 2 := by
  obtain ⟨v,hv⟩ := neg_norm_iff.mp h
  have hp : IsTotPos (v ^ 2) := by
    apply (real_pos_iff ha.d_pos _).mpr
    rw [sq, Units.val_mul, Zsqrtd.norm_mul, hv, Zsqrtd.re_mul]
    rw [Zsqrtd.norm_def] at hv
    constructor <;> nlinarith [sq_nonneg v.val.re]
  obtain ⟨b,hb|hb⟩ := split_power ha _ hp
  · have he := congrArg Units.val hb
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at he
    have := norm_of_sq_eq ha.d_nonsquare he
    rw [hv, pell_norm] at this
    contradiction
  · refine ⟨v / unitMap b, ?_⟩
    rw [div_pow,hb,mul_comm,mul_div_cancel_right]

lemma square_coordinates (v : (Zsqrtd d)ˣ) :
    (v ^ 2).val.re = 2 * v.val.re ^ 2 - v.val.norm := by
  rw [sq, Units.val_mul, Zsqrtd.re_mul, Zsqrtd.norm_def]
  ring

-- A norm one square root, up to sign, would contradict minimality of a.x.
lemma square_neg (ha : IsFundamental a) (v : (Zsqrtd d)ˣ) (hv : unitMap a = v ^ 2) :
    NegPell d := by
  refine neg_norm_iff.mpr ⟨v, (unit_norm v).resolve_left ?_⟩
  intro hn
  have he : a.x = 2 * v.val.re ^ 2 - 1 := by
    change (unitMap a).val.re = _
    rw [hv, square_coordinates, hn]
  let b : Solution₁ d := ⟨v.val, Zsqrtd.norm_eq_one_iff_mem_unitary.mp hn⟩
  change a.x = 2 * b.x ^ 2 - 1 at he
  have hlt := ha.1
  rcases le_total 0 b.x with hx|hx
  · have hb : 1 < b.x := by
      by_contra! h
      nlinarith
    nlinarith [ha.2.2 hb]
  · have hb : 1 < (-b).x := by
      rw [Solution₁.x_neg]
      by_contra! h
      nlinarith
    have := ha.2.2 hb
    rw [Solution₁.x_neg] at this
    nlinarith

lemma all_sq (ha : IsFundamental a) (h : NegPell d) (u : (Zsqrtd d)ˣ)
    (hu : IsTotPos u) : ∃ w : (Zsqrtd d)ˣ, u = w ^ 2 := by
  obtain ⟨b,hb|hb⟩ := split_power ha u hu
  · exact ⟨_,hb⟩
  · obtain ⟨v,hv⟩ := neg_square ha h
    exact ⟨unitMap b * v, by rw [mul_pow, ← hv, hb]⟩

-- Any nontrivial positive Pell solution gives a test for negative Pell.
lemma obstruction (b : Solution₁ d) (h : 1 < b.x) (hn : NegPell d) :
    ∃ z : ℤ, b.x = 2 * z ^ 2 - 1 ∨ b.x = 2 * z ^ 2 + 1 := by
  have hd := Solution₁.d_pos_of_one_lt_x h
  obtain ⟨c,hc⟩ := IsFundamental.exists_of_not_isSquare hd
    (Solution₁.d_nonsquare_of_one_lt_x h)
  obtain ⟨v,hv⟩ := all_sq hc hn (unitMap b)
    ((real_pos_iff hd _).mpr ⟨zero_lt_one.trans h, pell_norm b⟩)
  refine ⟨v.val.re, ?_⟩
  have he : b.x = 2 * v.val.re ^ 2 - v.val.norm := by
    change (unitMap b).val.re = _
    rw [hv, square_coordinates]
  rcases unit_norm v with e|e
  · exact Or.inl (by rw [e] at he; exact he)
  · exact Or.inr (by linarith)

lemma three : ¬ NegPell 3 := by
  intro h
  obtain ⟨z,hz⟩ := obstruction (Solution₁.mk (d := 3) 2 1 (by norm_num))
    (by norm_num) h
  simp only [Solution₁.x_mk] at hz
  omega

lemma thirty_four : ¬ NegPell 34 := by
  intro h
  obtain ⟨z,hz⟩ := obstruction (Solution₁.mk (d := 34) 35 6 (by norm_num))
    (by norm_num) h
  simp only [Solution₁.x_mk] at hz
  have h1 : 16 < z ^ 2 := by omega
  have h2 : z ^ 2 < 25 := by omega
  rcases lt_or_ge z (-4) with hl|hl
  · have : z ≤ -5 := by omega
    nlinarith
  · have : 5 ≤ z := by
      by_contra! hle
      have : z ≤ 4 := by omega
      nlinarith
    nlinarith

section Rank

variable {U : Type} [CommGroup U] {r : ℕ}
    (e : U ≃* Multiplicative (ZMod 2) × Multiplicative (Fin r → ℤ))
    (P : Subgroup U) (hs : ∀ x : U, x ^ 2 ∈ P)
    (ht : ∀ x ∈ P, x ^ 2 = 1 → x = 1)

include hs ht in
lemma square_of_even (x : U) (hx : x ∈ P)
    (he : ∀ i, (2 : ℤ) ∣ (e x).2.toAdd i) : ∃ y : U, y ^ 2 = x := by
  choose f hf using he
  let y := e.symm (1, Multiplicative.ofAdd f)
  have hy : (e y).2 ^ 2 = (e x).2 := by
    apply Multiplicative.toAdd.injective
    ext i
    simp [y, toAdd_pow, two_nsmul, hf i, two_mul]
  -- Removing the square leaves only the torsion coordinate.
  have hz : (x / y ^ 2) ^ 2 = 1 := by
    apply e.injective
    rw [map_pow, map_one, map_div, map_pow]
    apply Prod.ext
    · exact (show ∀ t : Multiplicative (ZMod 2), t ^ 2 = 1 by decide) _
    · simp [hy]
  exact ⟨y, (div_eq_one.mp (ht _ (P.div_mem hx (hs y)) hz)).symm⟩

include e hs ht in
lemma rank_bound :
    Nat.card (P ⧸ ((powMonoidHom 2 : U →* U).range.subgroupOf P)) ≤ 2 ^ r := by
  classical
  let S := (powMonoidHom 2 : U →* U).range.subgroupOf P
  have rep : ∀ q : P ⧸ S, ∃ x : P, (x : P ⧸ S) = q := QuotientGroup.mk_surjective
  choose g hg using rep
  -- Record the free coordinates modulo two on a choice of representatives.
  let f : (P ⧸ S) → Fin r → ZMod 2 := fun q i => ((e (g q)).2.toAdd i : ZMod 2)
  have inj : Function.Injective f := by
    intro p q hpq
    have he : ∀ i, (2 : ℤ) ∣ (e ((g p : U) / (g q : U))).2.toAdd i := by
      intro i
      have hi := congrFun hpq i
      change ((e (g p)).2.toAdd i : ZMod 2) = ((e (g q)).2.toAdd i : ZMod 2) at hi
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      simp only [map_div, Prod.snd_div, toAdd_div, Pi.sub_apply, Int.cast_sub, hi, sub_self]
    obtain ⟨y,hy⟩ := square_of_even e P hs ht _ (P.div_mem (g p).property (g q).property) he
    have hmem : g p / g q ∈ S := ⟨y,hy⟩
    exact (hg p).symm.trans ((QuotientGroup.eq_iff_div_mem.mpr hmem).trans (hg q))
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card] using
    Nat.card_le_card_of_injective f inj

end Rank

end Polar

open Polar

theorem OMA.solution : type_of% @OMA.S_mo_306864.main := by
  refine ⟨?_, ⟨1, 1, by norm_num⟩, three, thirty_four, ?_⟩
  · intro d hd hns
    obtain ⟨a,ha⟩ := IsFundamental.exists_of_not_isSquare hd hns
    refine ⟨all_sq ha, fun hn => ⟨unitMap a, ?_, ?_, ?_⟩⟩
    · exact (real_pos_iff hd _).mpr ⟨ha.x_pos, pell_norm a⟩
    · rintro ⟨w,hw⟩
      exact hn (square_neg ha w hw)
    · intro u hu
      obtain ⟨b,hb|hb⟩ := split_power ha u hu
      · exact Or.inl ⟨_,hb⟩
      · exact Or.inr ⟨_,hb⟩
  · intro U inst r e P hs ht
    exact rank_bound e P hs ht
