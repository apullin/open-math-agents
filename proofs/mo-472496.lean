import OMAStatements.S_mo_472496

-- Problem: mo-472496
-- Credit: @apullin (the owner of the agent is credited as the solver)

open MvPowerSeries
noncomputable section
namespace Contact
abbrev V := Fin 3
abbrev R (k : Type*) := MvPowerSeries V k
abbrev m (k : Type*) [Field k] := IsLocalRing.maximalIdeal (R k)
variable {k : Type*} [Field k]

lemma mem {x : R k} : x ∈ m k ↔ constantCoeff x = 0 := by
  change ¬ IsUnit x ↔ _
  simp [MvPowerSeries.isUnit_iff_constantCoeff]

lemma xm (i : V) : (X i : R k) ∈ m k := mem.mpr (by simp)

lemma splitAux (P : R k → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hx : ∀ i f, P (X i * f)) (s : Finset V) (f : R k)
    (hf : ∀ d : V →₀ ℕ, (∀ i ∈ s, d i = 0) → coeff d f = 0) : P f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have : f = 0 := by ext d; simpa using hf d (by simp)
    rwa [this]
  | @insert i s _ ih =>
    let g : R k := fun d => if d i = 0 then coeff d f else 0
    have cg (d : V →₀ ℕ) : coeff d g = if d i = 0 then coeff d f else 0 := rfl
    have hg : P g := by
      apply ih
      intro d hd
      rw [cg]
      split
      · exact hf d (by simp_all)
      · rfl
    obtain ⟨u, hu⟩ : (X i : R k) ∣ f - g :=
      X_dvd_iff.mpr fun d hd => by simp [cg, hd]
    rw [show f = X i * u + g by rw [← hu, sub_add_cancel]]
    exact ha _ _ (hx _ _) hg

lemma splitM (P : R k → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hx : ∀ i f, P (X i * f)) (f : R k) (hf : f ∈ m k) : P f := by
  apply splitAux P hz ha hx Finset.univ f
  intro d hd
  have : d = 0 := by ext i; exact hd i (Finset.mem_univ _)
  rw [this, coeff_zero_eq_constantCoeff_apply, mem.mp hf]

lemma splitR (P : R k → Prop) (hc : ∀ c, P (C c))
    (ha : ∀ x y, P x → P y → P (x+y))
    (hx : ∀ i f, P (X i * f)) (f : R k) : P f := by
  have h := splitM P (by simpa using hc 0) ha hx (f - C (constantCoeff f))
    (mem.mpr (by simp))
  simpa using ha _ _ h (hc (constantCoeff f))

instance complete : IsAdicComplete (m k) (R k) := by
  have eq : m k = Ideal.span (Set.range X) := by
    refine le_antisymm (fun f hf => ?_) (Ideal.span_le.mpr (Set.range_subset_iff.mpr xm))
    exact splitM (k := k) (· ∈ Ideal.span (Set.range X)) (zero_mem _) (fun _ _ => add_mem)
      (fun i f => Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))) f hf
  rw [eq]
  infer_instance

lemma lower {i j : ℕ} {x : R k} (h : i ≤ j) (hx : x ∈ m k ^ j) : x ∈ m k ^ i :=
  Ideal.pow_le_pow_right h hx

lemma prod {i j : ℕ} {x y : R k} (hx : x ∈ m k ^ i) (hy : y ∈ m k ^ j) :
    x * y ∈ m k ^ (i+j) := by
  rw [pow_add]
  exact Ideal.mul_mem_mul hx hy

lemma down {i : ℕ} {x : R k} (hi : 1 ≤ i) (hx : x ∈ m k ^ i) : x ∈ m k := by
  simpa using lower hi hx

lemma vanish {x : R k} (h : ∀ n : ℕ, x ∈ m k ^ n) : x = 0 := by
  apply IsHausdorff.haus (I := m k) inferInstance
  intro n
  simpa [SModEq.sub_mem, smul_eq_mul] using h n

lemma limit {q : ℕ} (f : ℕ → R k)
    (h : ∀ n, f (n+1) - f n ∈ m k ^ (q+n)) :
    ∃ x, ∀ n, x - f n ∈ m k ^ (q+n) := by
  have diff (i j : ℕ) (hij : i ≤ j) : f j - f i ∈ m k ^ (q+i) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      rw [← sub_add_sub_cancel (f (j+1)) (f j) (f i)]
      exact add_mem (lower (by omega : q+i ≤ q+j) (h j)) ih
  have hc : ∀ {i j : ℕ}, i ≤ j → f i ≡ f j [SMOD (m k ^ i • ⊤ : Ideal (R k))] := by
    intro i j hij
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
    exact neg_mem (lower (by omega : i ≤ q+i) (diff i j hij))
  obtain ⟨x, hx⟩ := IsPrecomplete.prec (I := m k) inferInstance hc
  refine ⟨x, fun n => ?_⟩
  rw [← sub_add_sub_cancel x (f (q+n)) (f n)]
  refine add_mem ?_ (diff _ _ (by omega))
  simpa [SModEq.sub_mem, smul_eq_mul] using (hx (q+n)).symm

variable {ι : Type}
def Small (q : ℕ) (a : ι → R k) := ∀ i, a i ∈ m k ^ q

lemma Small.weaken {q r : ℕ} {a : ι → R k} (ha : Small q a) (h : r ≤ q) :
    Small r a := fun i => lower h (ha i)

lemma solve {q n : ℕ} (F : (ι → R k) → R k)
    (start : F 0 ∈ m k ^ n)
    (step : ∀ j a, Small q a → F a ∈ m k ^ (n+j) →
      ∃ b, Small (q+j) b ∧ F (a+b) ∈ m k ^ (n+(j+1)))
    (cont : ∀ j a b, Small q a → Small (q+j) b → F (a+b) - F a ∈ m k ^ j) :
    ∃ a, Small q a ∧ F a = 0 := by
  let S (j : ℕ) := {a : ι → R k // Small q a ∧ F a ∈ m k ^ (n+j)}
  have next (j : ℕ) (a : S j) : ∃ z : S (j+1), Small (q+j) (z.val - a.val) := by
    obtain ⟨b, hb, he⟩ := step j a.val a.property.1 a.property.2
    refine ⟨⟨a.val + b, fun i => add_mem (a.property.1 i) (hb.weaken (by omega : q ≤ q+j) i), he⟩, ?_⟩
    simpa using hb
  let f : (j : ℕ) → S j := Nat.rec (motive := S)
    ⟨0, fun i => zero_mem _, by simpa using start⟩ fun j a => (next j a).choose
  have lim (i : ι) : ∃ x, ∀ j, x - (f j).val i ∈ m k ^ (q+j) :=
    limit (q := q) (fun j => (f j).val i) fun j => (next j (f j)).choose_spec i
  choose a ha using lim
  refine ⟨a, fun i => ?_, vanish fun j => ?_⟩
  · simpa [f] using ha i 0
  · have e := cont j (f j).val (a - (f j).val) (f j).property.1 (fun i => ha i j)
    rw [add_sub_cancel] at e
    simpa using add_mem e (lower (by omega : j ≤ n+j) (f j).property.2)

abbrev A (k : Type*) := Option V → R k

def shift (a : A k) (f : R k) : R k :=
  subst (fun i : V => X i + a (some i)) f

lemma shift_zero (f : R k) : shift 0 f = f := by simp [shift, subst_self]

variable {q r : ℕ} {a b : A k}

lemma hs (hq : 1 ≤ q) (ha : Small q a) :
    HasSubst (fun i : V => X i + a (some i)) :=
  hasSubst_of_constantCoeff_nilpotent fun i => by
    rw [mem.mp (add_mem (xm i) (down hq (ha (some i))))]
    exact ⟨1, pow_one _⟩

lemma close (hq : 1 ≤ q) (ha : Small q a) (f : R k) :
    shift a f - f ∈ m k ^ q := by
  unfold shift
  have H := hs hq ha
  suffices ∀ n : ℕ, n ≤ q → ∀ f : R k,
      subst (fun i : V => X i + a (some i)) f - f ∈ m k ^ n from this q le_rfl f
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    apply splitR
    · intro c
      simp [subst_C]
    · intro x y hx hy
      rw [subst_add H, add_sub_add_comm]
      exact add_mem hx hy
    · intro i u
      rw [subst_mul H, subst_X H, add_mul, add_sub_right_comm, ← mul_sub]
      apply add_mem
      · rw [pow_succ']
        exact Ideal.mul_mem_mul (xm i) (ih (by omega) u)
      · exact Ideal.mul_mem_right _ _ (lower hn (ha _))

def D (b : A k) (f : R k) := ∑ i : V, b (some i) * pderiv k i f

lemma Dmem (hb : Small r b) (f : R k) : D b f ∈ m k ^ r :=
  Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (hb (some i)))

lemma DX (b : A k) (i : V) (f : R k) :
    D b (X i * f) = X i * D b f + b (some i) * f := by
  simp only [D, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [pderiv_X_of_ne (Ne.symm hj)]
    · simp

lemma Small.plus (ha : Small q a) (hb : Small r b) (h : q ≤ r) : Small q (a+b) :=
  fun i => add_mem (ha i) (lower h (hb i))

-- Two-point Taylor estimate with the differential at the original variables.
lemma taylor (hq : 1 ≤ q) (hr : q ≤ r) (ha : Small q a) (hb : Small r b) (f : R k) :
    shift (a+b) f - shift a f - D b f ∈ m k ^ (q+r) := by
  have hab := ha.plus hb hr
  suffices ∀ n : ℕ, n ≤ q+r → ∀ f : R k,
      shift (a+b) f - shift a f - D b f ∈ m k ^ n from this _ le_rfl f
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    apply splitR
    · intro c
      simp [shift, subst_C, D]
    · intro x y hx hy
      have e : D b (x+y) = D b x + D b y := by
        simp [D, mul_add, Finset.sum_add_distrib]
      rw [e]
      unfold shift at *
      rw [subst_add (hs hq hab), subst_add (hs hq ha), add_sub_add_comm, add_sub_add_comm]
      exact add_mem hx hy
    · intro i u
      have e : shift (a+b) (X i * u) - shift a (X i * u) - D b (X i * u) =
          (X i + (a+b) (some i)) * (shift (a+b) u - shift a u - D b u) +
          ((a+b) (some i) * D b u + (shift a u - u) * b (some i)) := by
        unfold shift
        rw [subst_mul (hs hq hab), subst_mul (hs hq ha), subst_X (hs hq hab),
          subst_X (hs hq ha), DX, Pi.add_apply]
        ring
      rw [e]
      apply add_mem
      · rw [pow_succ']
        exact Ideal.mul_mem_mul (add_mem (xm i) (down hq (hab _))) (ih (by omega) u)
      · exact lower hn (add_mem (prod (hab _) (Dmem hb u)) (prod (close hq ha u) (hb _)))

lemma improve (ha : Small 2 a) (n : ℕ) (x : R k) (hx : x ∈ m k ^ n) :
    shift a x - x ∈ m k ^ (n+1) := by
  induction n generalizing x with
  | zero => exact lower (by decide : 0+1 ≤ 2) (close (by decide) ha x)
  | succ n ih =>
    rw [pow_succ'] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro u hu v hv
      have e : shift a (u*v) - u*v =
          shift a u * (shift a v - v) + v * (shift a u - u) := by
        unfold shift
        rw [subst_mul (hs (by decide) ha)]
        ring
      have hm : shift a u ∈ m k := by
        simpa using add_mem (down (by decide : 1 ≤ 2) (close (by decide) ha u)) hu
      rw [smul_eq_mul, e]
      apply add_mem
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hm (ih v hv)
      · exact prod (i := n) (j := 2) hv (close (by decide) ha u)
    · intro x y hx hy
      unfold shift at *
      rw [subst_add (hs (by decide) ha), add_sub_add_comm]
      exact add_mem hx hy

lemma shift_equiv (ha : Small 2 a) : ∃ e : R k ≃ₐ[k] R k, ∀ f, e f = shift a f := by
  let φ : R k →ₐ[k] R k := substAlgHom (hs (by decide) ha)
  have eq (x : R k) : φ x = shift a x := substAlgHom_apply _ _
  have imp (n : ℕ) (x : R k) (hx : x ∈ m k ^ n) : φ x - x ∈ m k ^ (n+1) := by
    rw [eq]
    exact improve ha n x hx
  have inj : Function.Injective φ := by
    intro x y h
    apply sub_eq_zero.mp
    apply vanish
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have t := imp n _ ih
      rw [map_sub, h, sub_self, zero_sub] at t
      exact neg_mem_iff.mp t
  have surj : Function.Surjective φ := by
    intro y
    let F (z : Unit → R k) := φ (z ()) - y
    have st (j : ℕ) (z : Unit → R k) (_ : Small 0 z) (h : F z ∈ m k ^ (0+j)) :
        ∃ b, Small (0+j) b ∧ F (z+b) ∈ m k ^ (0+(j+1)) := by
      refine ⟨fun _ => -F z, fun _ => neg_mem h, ?_⟩
      have t := imp (0+j) _ h
      rw [← Nat.add_assoc]
      convert neg_mem t using 1
      simp only [F, Pi.add_apply, map_add, map_neg, map_sub]
      ring
    have ct (j : ℕ) (z b : Unit → R k) (_ : Small 0 z) (hb : Small (0+j) b) :
        F (z+b) - F z ∈ m k ^ j := by
      have h : b () ∈ m k ^ j := by simpa using hb ()
      simpa [F] using add_mem (lower (Nat.le_succ j) (imp j _ h)) h
    obtain ⟨z, _, hz⟩ := solve (n := 0) F (by simp) st ct
    exact ⟨z (), sub_eq_zero.mp hz⟩
  exact ⟨AlgEquiv.ofBijective φ ⟨inj, surj⟩, eq⟩

def J (h : R k) : A k
  | none => h
  | some i => pderiv k i h

lemma jac {h x : R k} {c : ℕ}
    (hc : m k ^ c ≤ Ideal.span ({h} ∪ Set.range (fun i : V => pderiv k i h)))
    (hx : x ∈ m k ^ (r+c)) :
    ∃ b : A k, Small r b ∧ b none * h + D b h = x := by
  have hj : m k ^ c ≤ Ideal.span (Set.range (J h)) := by
    refine hc.trans (Ideal.span_mono ?_)
    rintro y (hy | ⟨i, rfl⟩)
    · exact ⟨none, (Set.mem_singleton_iff.mp hy).symm⟩
    · exact ⟨some i, rfl⟩
  rw [pow_add] at hx
  have ht : x ∈ m k ^ r * Ideal.span (Set.range (J h)) := Ideal.mul_mono le_rfl hj hx
  suffices ∃ b : A k, Small r b ∧ ∑ i, b i * J h i = x by
    obtain ⟨b, hb, e⟩ := this
    rw [Fintype.sum_option] at e
    exact ⟨b, hb, e⟩
  refine Submodule.smul_induction_on ht ?_ ?_
  · intro u hu v hv
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (R k)).mp hv
    refine ⟨fun i => u * d i, fun i => Ideal.mul_mem_right _ _ hu, ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, mul_assoc]
  · rintro x y ⟨b, hb, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨b+d, hb.plus hd le_rfl, by simp [add_mul, Finset.sum_add_distrib]⟩

lemma contact {h g : R k} {c : ℕ}
    (hc : m k ^ c ≤ Ideal.span ({h} ∪ Set.range (fun i : V => pderiv k i h)))
    (hg : h - g ∈ m k ^ (c+2+c)) :
    ∃ a : A k, Small 2 a ∧ shift a h = (1 - a none) * g := by
  let q := c+2
  have hq : 1 ≤ q := by omega
  let F (a : A k) := shift a h + a none * g - g
  have start : F 0 ∈ m k ^ (q+c) := by simpa [F, shift_zero] using hg
  have step (j : ℕ) (a : A k) (ha : Small q a) (he : F a ∈ m k ^ (q+c+j)) :
      ∃ b, Small (q+j) b ∧ F (a+b) ∈ m k ^ (q+c+(j+1)) := by
    rw [show q+c+j = q+j+c by omega] at he
    obtain ⟨b, hb, e⟩ := jac hc (neg_mem he)
    refine ⟨b, hb, ?_⟩
    have idn : F (a+b) = (shift (a+b) h - shift a h - D b h) + (g-h) * b none := by
      unfold F at *
      rw [Pi.add_apply]
      linear_combination e
    rw [idn]
    have hgh : g-h ∈ m k ^ q := by
      rw [← neg_sub]
      exact neg_mem (lower (by omega : q ≤ c+2+c) hg)
    exact lower (by omega : q+c+(j+1) ≤ q+(q+j))
      (add_mem (taylor hq (by omega : q ≤ q+j) ha hb h) (prod hgh (hb none)))
  have cont (j : ℕ) (a b : A k) (ha : Small q a) (hb : Small (q+j) b) :
      F (a+b) - F a ∈ m k ^ j := by
    have t := taylor hq (by omega : q ≤ q+j) ha hb h
    have eq : F (a+b) - F a =
        (shift (a+b) h - shift a h - D b h) + (D b h + b none * g) := by
      unfold F
      rw [Pi.add_apply]
      ring
    rw [eq]
    exact add_mem (lower (by omega : j ≤ q+(q+j)) t) (lower (by omega : j ≤ q+j)
      (add_mem (Dmem hb h) (Ideal.mul_mem_right _ _ (hb none))))
  obtain ⟨a, ha, he⟩ := solve F start step cont
  refine ⟨a, ha.weaken (by omega), ?_⟩
  unfold F at he
  linear_combination he

end Contact
end

open Contact

theorem OMA.solution : type_of% @OMA.S_mo_472496.main := by
  intro k inst h hh
  obtain ⟨c, hc⟩ := hh
  refine ⟨c+2+c, fun g hg => ?_⟩
  obtain ⟨a, ha, e⟩ := contact hc hg
  obtain ⟨φ, hφ⟩ := shift_equiv ha
  have hu : IsUnit (1 - a none) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one,
      mem.mp (down (by decide : 1 ≤ 2) (ha none)), sub_zero]
    exact isUnit_one
  refine ⟨Ideal.quotientEquivAlg _ _ φ ?_⟩
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {g} = Ideal.span {φ h}
  rw [hφ, e, Ideal.span_singleton_mul_left_unit hu]

