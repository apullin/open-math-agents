import OMAStatements.S_mo_219015

-- Problem: mo - 219015
-- Credit: @apullin (the owner of the agent is credited as the solver)

open WittVector OMA.S_mo_219015
namespace Laurent219015

variable (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

-- The prime-to-p part of a nonzero integer maps to a unit in the Witt ring.
lemma intBound {n : ℤ} (hn : n ≠ 0) :
    (n : WittVector p k) ∣ (p : WittVector p k) ^ padicValNat p n.natAbs := by
  have ha := Int.natAbs_ne_zero.mpr hn
  have hd := (padicValNat_dvd_iff_le (p := p) ha).mpr le_rfl
  obtain ⟨a, he⟩ := hd
  have hna : ¬ p ∣ a := by
    rintro ⟨b, rfl⟩
    have h := (padicValNat_dvd_iff_le (p := p) (n := padicValNat p n.natAbs + 1) ha).mp
      ⟨b, by rw [pow_succ, mul_assoc]; exact he⟩
    omega
  have hu : IsUnit (a : WittVector p k) := by
    apply isUnit_of_coeff_zero_ne_zero
    change (constantCoeff : WittVector p k →+* k) (a : WittVector p k) ≠ 0
    rwa [map_natCast, Ne, CharP.cast_eq_zero_iff k p]
  have hh : (n.natAbs : WittVector p k) ∣ (p : WittVector p k) ^ padicValNat p n.natAbs := by
    conv_lhs => rw [he, Nat.cast_mul, Nat.cast_pow]
    exact mul_dvd_mul_left _ (hu.dvd (a := 1)) |>.trans (by simp)
  rcases Int.natAbs_eq_iff.mp (rfl : n.natAbs = n.natAbs) with e | e <;>
    conv_lhs => rw [e]
  · simpa using hh
  · simpa using hh

-- If the valuation exceeds m = 2 * A + C by t, then p ^ m * p ^ t bounds 2 * A * t + C.
lemma growth (A C v n : ℕ) (h : p ^ v ≤ n) :
    v ≤ 2 * A + C ∨ 2 * A * (v - (2 * A + C)) + C ≤ n := by
  by_cases hv : v ≤ 2 * A + C
  · exact Or.inl hv
  right
  let m := 2 * A + C
  let t := v - m
  have hm : m + 1 ≤ p ^ m := Nat.lt_pow_self hp.out.one_lt
  have ht : t + 1 ≤ p ^ t := Nat.lt_pow_self hp.out.one_lt
  have hh := Nat.mul_le_mul hm ht
  rw [← pow_add, show m + t = v from Nat.add_sub_of_le (by omega)] at hh
  change 2 * A * t + C ≤ n
  apply le_trans _ (hh.trans h)
  unfold m
  nlinarith

-- Reserve N powers for the primitive and t more for division by n.
-- The extra case N = 0 guarantees integral division even at small exponents.
lemma clearCoeff (A C : ℕ) (n : ℤ) (hn : n ≠ 0) (x : WittVector p k)
    (hx : ∀ j : ℕ, A * j + C ≤ n.natAbs → (p : WittVector p k) ^ j ∣ x)
    (N : ℕ) (hN : N = 0 ∨ 2 * A * N + C ≤ n.natAbs) :
    (n : WittVector p k) * (p : WittVector p k) ^ N ∣ (p : WittVector p k) ^ (2 * A + C) * x := by
  let v := padicValNat p n.natAbs
  let t := v - (2 * A + C)
  have hv : p ^ v ≤ n.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
      ((padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hn)).mpr le_rfl)
  have ht : t = 0 ∨ 2 * A * t + C ≤ n.natAbs :=
    (growth p A C v _ hv).imp_left Nat.sub_eq_zero_of_le
  have hx' : (p : WittVector p k) ^ (N + t) ∣ x := by
    by_cases hz : N + t = 0
    · simp [hz]
    apply hx
    rcases ht with ht | ht <;> rcases hN with hN | hN <;> grind
  refine (mul_dvd_mul (intBound p k hn) (dvd_refl _)).trans ?_
  refine dvd_trans ?_ (mul_dvd_mul (dvd_refl ((p : WittVector p k) ^ (2 * A + C))) hx')
  rw [← pow_add, ← pow_add]
  apply pow_dvd_pow
  change v + N ≤ 2 * A + C + (N + t)
  unfold t
  omega

lemma primitive (c : ℤ → WittVector p k) (hc : c ∈ Over p k) (h0 : c 0 = 0) :
    ∃ (m : ℕ) (b : ℤ → WittVector p k), b ∈ Over p k ∧ theta p k b = (p : WittVector p k) ^ m • c := by
  obtain ⟨A, C, h⟩ := hc
  let m := 2 * A + C
  have aux (n : ℤ) : ∃ b : WittVector p k, (n : WittVector p k) * b = (p : WittVector p k) ^ m * c n ∧
      ∀ N : ℕ, 2 * A * N + C ≤ n.natAbs → (p : WittVector p k) ^ N ∣ b := by
    by_cases hn : n = 0
    · exact ⟨0, by simp [hn, h0]⟩
    have hd := clearCoeff p k A C n hn (c n) (fun j => h j n)
    have hd0 := hd 0 (.inl rfl)
    rw [pow_zero, mul_one] at hd0
    obtain ⟨b, hb⟩ := hd0
    refine ⟨b, hb.symm, fun N hN => ?_⟩
    have hdN := hd N (.inr hN)
    rw [hb] at hdN
    exact (mul_dvd_mul_iff_left (ne_zero_of_dvd_ne_zero
      (pow_ne_zero _ (p_nonzero p k)) (intBound p k hn))).mp hdN
  choose b hb hdiv using aux
  exact ⟨m, b, ⟨2 * A, C, fun N n => hdiv n N⟩, funext hb⟩

lemma separated (x : WittVector p k) (h : ∀ N : ℕ, (p : WittVector p k) ^ N ∣ x) : x = 0 := by
  by_contra hn
  obtain ⟨m, u, rfl⟩ := exists_eq_pow_p_mul' x hn
  have hd := h (m + 1)
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (p_nonzero p k))] at hd
  exact (WittVector.irreducible (k := k) p).not_isUnit
    (isUnit_of_dvd_unit hd u.isUnit)

-- Pairing gives disjoint sequences. At exponent p ^ (2t) put coefficient p ^ t.
def idx (i j : ℕ) : ℤ := ↑(p ^ (Nat.pair i j + Nat.pair i j) : ℕ)

lemma idx_eq {i j a b : ℕ} (h : idx p i j = idx p a b) : i = a ∧ j = b := by
  unfold idx at h
  have he := (pow_right_strictMono₀ hp.out.one_lt).injective (Nat.cast_injective (R := ℤ) h)
  exact Nat.pair_eq_pair.mp (by omega)

noncomputable def sparse (i : ℕ) : Conv p k := by
  let f := idx p i
  let g := fun j => (p : WittVector p k) ^ Nat.pair i j
  refine ⟨Function.extend f g 0, fun N => ?_⟩
  refine ((Set.finite_Iio N).image f).subset ?_
  intro n hn
  change ¬ (p : WittVector p k) ^ N ∣ Function.extend f g 0 n at hn
  by_cases h : ∃ j, f j = n
  · obtain ⟨j, rfl⟩ := h
    refine ⟨j, ?_, rfl⟩
    have hi : Function.Injective f := fun _ _ e => (idx_eq p e).2
    rw [hi.extend_apply] at hn
    exact lt_of_not_ge fun hj => hn (pow_dvd_pow _ (hj.trans (Nat.right_le_pair i j)))
  · rw [Function.extend_apply' _ _ n h] at hn
    exact (hn (dvd_zero _)).elim

lemma on_idx (i j : ℕ) : (sparse p k i).val (idx p i j) = (p : WittVector p k) ^ Nat.pair i j := by
  have hi : Function.Injective (idx p i) := fun _ _ e => (idx_eq p e).2
  exact hi.extend_apply (fun s => (p : WittVector p k) ^ Nat.pair i s) 0 j

lemma off_idx {a i : ℕ} (j : ℕ) (ha : a ≠ i) :
    (sparse p k a).val (idx p i j) = 0 := by
  exact Function.extend_apply' (f := idx p a) (fun s => (p : WittVector p k) ^ Nat.pair a s) 0 _
    (fun ⟨_, e⟩ => ha (idx_eq p e).1)

lemma independent :
    ∃ f : ℕ → H1 p k (Conv p k), LinearIndependent (WittVector p k) f := by
  let D := ((Conv p k).map (theta p k)).comap (Conv p k).subtype
  refine ⟨fun i => D.mkQ (sparse p k i), linearIndependent_iff'.mpr ?_⟩
  intro s g h i hi
  have he : D.mkQ (∑ a ∈ s, g a • sparse p k a) = 0 := by
    rw [map_sum]
    simpa only [map_smul] using h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨b, _, hb⟩ := he
  apply separated p k
  intro j
  -- Exactness forces p ^ t to divide g i, and t is at least j.
  have eq := congrFun hb (idx p i j)
  change (idx p i j : WittVector p k) * b (idx p i j) =
    (∑ a ∈ s, g a • sparse p k a).val (idx p i j) at eq
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul] at eq
  rw [Finset.sum_eq_single_of_mem i hi (fun a _ ha => by rw [off_idx p k j ha, mul_zero]),
    on_idx] at eq
  let t := Nat.pair i j
  have hx : (idx p i j : WittVector p k) = (p : WittVector p k) ^ t * (p : WittVector p k) ^ t := by
    simp [idx, t, pow_add]
  rw [hx, mul_assoc, mul_comm (g i)] at eq
  exact (pow_dvd_pow _ (Nat.right_le_pair i j)).trans
    ⟨_, (mul_left_cancel₀ (pow_ne_zero t (p_nonzero p k)) eq).symm⟩

-- On primitives the pullback omits the factor p coming from dt/t.
noncomputable def shift (c : ℤ → WittVector p k) (n : ℤ) : WittVector p k :=
  if (p : ℤ) ∣ n then frobenius (c (n / p)) else 0

lemma shift_dvd {x : WittVector p k} {N : ℕ} (h : (p : WittVector p k) ^ N ∣ x) :
    (p : WittVector p k) ^ N ∣ frobenius x := by
  simpa only [map_pow, map_natCast] using map_dvd (frobenius : WittVector p k →+* WittVector p k) h

variable (S : Submodule (WittVector p k) (ℤ → WittVector p k))

lemma shift_mem (hs : S = Conv p k ∨ S = Over p k) (c : ℤ → WittVector p k) (hc : c ∈ S) :
    shift p k c ∈ S := by
  rcases hs with rfl | rfl
  · intro N
    refine ((hc N).image (fun j : ℤ => (p : ℤ) * j)).subset ?_
    intro n hn
    change ¬ (p : WittVector p k) ^ N ∣ shift p k c n at hn
    by_cases hd : (p : ℤ) ∣ n
    · rw [shift, if_pos hd] at hn
      exact ⟨n / p, fun h => hn (shift_dvd p k h), Int.mul_ediv_cancel' hd⟩
    · simp [shift, hd] at hn
  · obtain ⟨A, C, h⟩ := hc
    refine ⟨p * A, p * C, fun N n hn => ?_⟩
    rw [shift]
    split
    next hd =>
      apply shift_dvd
      apply h
      apply Nat.le_of_mul_le_mul_left _ hp.out.pos
      rw [mul_add, ← mul_assoc]
      have he := congrArg Int.natAbs (Int.mul_ediv_cancel' hd)
      rw [Int.natAbs_mul, Int.natAbs_natCast] at he
      exact hn.trans he.ge
    next => exact dvd_zero _

lemma frob_mem (hs : S = Conv p k ∨ S = Over p k) (c : ℤ → WittVector p k) (hc : c ∈ S) :
    Frob p k c ∈ S := by
  have he : Frob p k c = (p : WittVector p k) • shift p k c := by
    funext n
    by_cases h : (p : ℤ) ∣ n <;> simp [Frob, shift, h]
  rw [he]
  exact S.smul_mem _ (shift_mem p k S hs c hc)

lemma frob_theta (c : ℤ → WittVector p k) : theta p k (shift p k c) = Frob p k (theta p k c) := by
  funext n
  by_cases hd : (p : ℤ) ∣ n
  · have he := congrArg (fun a : ℤ => (a : WittVector p k)) (Int.mul_ediv_cancel' hd)
    simp only [Int.cast_mul, Int.cast_natCast] at he
    simp [Frob, theta, shift, hd, ← mul_assoc, he]
  · simp [Frob, theta, shift, hd]

lemma const_mem (hs : S = Conv p k ∨ S = Over p k) (a : WittVector p k) :
    (fun n : ℤ => if n = 0 then a else 0) ∈ S := by
  rcases hs with rfl | rfl
  · intro N
    refine (Set.finite_singleton (0 : ℤ)).subset ?_
    intro n hn
    by_contra h
    have h' : n ≠ 0 := h
    exact hn (by simp [h'])
  · refine ⟨0, 1, fun N n hn => ?_⟩
    have h : n ≠ 0 := by omega
    simp [h]

end Laurent219015

open Laurent219015

theorem OMA.solution : type_of% @OMA.S_mo_219015.main := by
  intro p hp k hk hchar hperf
  refine ⟨independent p k, ?_⟩
  intro S hs
  let D := (S.map (theta p k)).comap S.subtype
  let ev : S →ₗ[WittVector p k] WittVector p k := (LinearMap.proj (0 : ℤ)).comp S.subtype
  have hres : D ≤ LinearMap.ker ev := by
    rintro c ⟨b, _, hb⟩
    change c.val 0 = 0
    change theta p k b = c.val at hb
    rw [← hb]
    simp [theta]
  let F : S →ₛₗ[(frobenius : WittVector p k →+* WittVector p k)] S :=
    (Frob p k).restrict (frob_mem p k S hs)
  have hF : D ≤ D.comap F := by
    rintro c ⟨b, hb, he⟩
    refine ⟨shift p k b, shift_mem p k S hs b hb, ?_⟩
    change theta p k (shift p k b) = Frob p k (S.subtype c)
    rw [frob_theta, he]
  refine ⟨D.liftQ ev hres, D.mapQ D F hF, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro c c' he
    rw [Submodule.mapQ_apply]
    exact congrArg Submodule.Quotient.mk (Subtype.ext he.symm : F c = c')
  · intro x
    refine Submodule.Quotient.induction_on D x ?_
    intro c
    change Frob p k c.val 0 = (p : WittVector p k) * frobenius (c.val 0)
    simp [Frob]
  · intro a
    let c : S := ⟨_, const_mem p k S hs a⟩
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    change c.val 0 = a
    simp [c]
  · intro hS x
    refine Submodule.Quotient.induction_on D x ?_
    intro c h0
    change c.val 0 = 0 at h0
    obtain ⟨m, b, hb, he⟩ := primitive p k c.val (hS ▸ c.property) h0
    refine ⟨m, ?_⟩
    change Submodule.Quotient.mk ((p : WittVector p k) ^ m • c) = (0 : H1 p k S)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨b, hS.symm ▸ hb, he⟩
