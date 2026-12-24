import OMAStatements.S_mo_230676

-- Problem: mo-230676
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_230676 UpperHalfPlane Real Filter
noncomputable section
namespace Lines
variable {S : HyperbolicSurface}

-- Polar coordinates centered at p: K is the time coordinate and X,Y are spatial.
def K (p x : ℍ) := cosh (dist p x)
def X (p x : ℍ) := (x.re - p.re) / x.im
def Y (p x : ℍ) := K p x - p.im / x.im

lemma K_inj {x y z w : ℍ} (h : K x y = K z w) : dist x y = dist z w :=
  cosh_injOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr dist_nonneg) h

lemma gram (p x y : ℍ) :
    X p x * X p y + Y p x * Y p y = K p x * K p y - K x y := by
  have hp := p.im_pos
  have hx := x.im_pos
  have hy := y.im_pos
  unfold X Y K
  rw [cosh_dist', cosh_dist', cosh_dist']
  field_simp
  ring

lemma radius (p x : ℍ) : X p x ^ 2 + Y p x ^ 2 = sinh (dist p x) ^ 2 := by
  have h := gram p x x
  unfold K at h
  rw [dist_self, cosh_zero] at h
  nlinarith [cosh_sq_sub_sinh_sq (dist p x)]

lemma unique {p x y : ℍ} (hx : X p x = X p y) (hy : Y p x = Y p y)
    (hk : K p x = K p y) : x = y := by
  have h := gram p x y
  rw [← hx, ← hy, ← hk] at h
  apply dist_eq_zero.mp
  apply cosh_injOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr le_rfl)
  rw [cosh_zero]
  unfold K at h
  nlinarith [radius p x, cosh_sq_sub_sinh_sq (dist p x)]

lemma realize (p : ℍ) (a b c : ℝ) (hc : 0 < c) (h : a^2 + b^2 = c^2 - 1) :
    ∃ x : ℍ, K p x = c ∧ X p x = a ∧ Y p x = b := by
  have hd : 0 < c - b := by nlinarith [sq_nonneg a]
  have hp := p.im_pos
  let x : ℍ := ⟨⟨p.re + a * (p.im / (c - b)), p.im / (c - b)⟩, div_pos hp hd⟩
  have hi : x.im = p.im / (c - b) := rfl
  have hr : x.re = p.re + a * (p.im / (c - b)) := rfl
  have hk : K p x = c := by
    rw [K, cosh_dist', hi, hr]
    field_simp
    <;> nlinarith
  refine ⟨x, hk, ?_, ?_⟩
  · rw [X, hr, hi, add_sub_cancel_left, mul_div_cancel_right₀ _ (div_pos hp hd).ne']
  · rw [Y, hk, hi]
    field_simp
    <;> ring

lemma lineK {f : ℝ → ℍ} (hf : Isometry f) (s t : ℝ) :
    K (f s) (f t) = cosh (s - t) := by
  rw [K, hf.dist_eq, Real.dist_eq, cosh_abs]

lemma origin {f : ℝ → ℍ} (hf : Isometry f) (t : ℝ) :
    K (f 0) (f t) = cosh t := by rw [lineK hf, zero_sub, cosh_neg]

lemma along {f : ℝ → ℍ} (hf : Isometry f) {p : ℍ} (hp : f 0 = p) (s t : ℝ) :
    X p (f s) * sinh t = X p (f t) * sinh s ∧
    Y p (f s) * sinh t = Y p (f t) * sinh s := by
  subst p
  have dot (u v : ℝ) : X (f 0) (f u) * X (f 0) (f v) +
      Y (f 0) (f u) * Y (f 0) (f v) = sinh u * sinh v := by
    rw [gram, origin hf, origin hf, lineK hf, cosh_sub]
    ring
  have h : (X (f 0) (f s) * sinh t - X (f 0) (f t) * sinh s)^2 +
      (Y (f 0) (f s) * sinh t - Y (f 0) (f t) * sinh s)^2 = 0 := by
    linear_combination (sinh t)^2 * dot s s + (sinh s)^2 * dot t t -
      2 * sinh s * sinh t * dot s t
  exact ⟨by nlinarith [sq_nonneg (Y (f 0) (f s) * sinh t - Y (f 0) (f t) * sinh s)],
    by nlinarith [sq_nonneg (X (f 0) (f s) * sinh t - X (f 0) (f t) * sinh s)]⟩

lemma through (p q : ℍ) (h : p ≠ q) :
    ∃ f : ℝ → ℍ, Isometry f ∧ f 0 = p ∧ f (dist p q) = q := by
  let d := dist p q
  have hd : 0 < sinh d := sinh_pos_iff.mpr (dist_pos.mpr h)
  let a := X p q / sinh d
  let b := Y p q / sinh d
  have hab : a^2 + b^2 = 1 := by
    unfold a b
    field_simp
    exact radius p q
  have he (t : ℝ) := realize p (a * sinh t) (b * sinh t) (cosh t) (cosh_pos t)
    (by linear_combination (sinh t)^2 * hab - cosh_sq_sub_sinh_sq t)
  choose f hk hx hy using he
  refine ⟨f, Isometry.of_dist_eq fun s t => ?_, ?_, ?_⟩
  · apply cosh_injOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr dist_nonneg)
    rw [Real.dist_eq, cosh_abs, cosh_sub]
    have g := gram p (f s) (f t)
    rw [hk, hk, hx, hx, hy, hy] at g
    change K (f s) (f t) = _
    linear_combination g - sinh s * sinh t * hab
  · apply dist_eq_zero.mp
    rw [dist_comm]
    apply cosh_injOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr le_rfl)
    exact hk 0
  · apply unique (p := p)
    · exact (hx d).trans (div_mul_cancel₀ _ hd.ne')
    · exact (hy d).trans (div_mul_cancel₀ _ hd.ne')
    · exact hk d

lemma opposite (p x : ℍ) :
    ∃ y : ℍ, K p y = K p x ∧ X p y = -X p x ∧ Y p y = -Y p x :=
  realize p _ _ _ (cosh_pos _) (by
    unfold K
    nlinarith [radius p x, cosh_sq_sub_sinh_sq (dist p x)])

def R (p x : ℍ) := (opposite p x).choose

lemma rot (p x y : ℍ) : K (R p x) y = 2 * K p x * K p y - K x y := by
  obtain ⟨hk, hx, hy⟩ := (opposite p x).choose_spec
  have h := gram p (R p x) y
  unfold R at h
  rw [hk, hx, hy] at h
  unfold R
  linarith [gram p x y]

lemma isoR (p : ℍ) : Isometry (R p) := by
  apply Isometry.of_dist_eq
  intro x y
  apply K_inj
  have hk : K p (R p y) = K p y := (opposite p y).choose_spec.1
  have sym (a b : ℍ) : K a b = K b a := by rw [K, dist_comm, K]
  rw [rot, hk, sym x, rot, sym y x]
  ring

lemma commute {g : ℍ → ℍ} (hg : Isometry g) (p x : ℍ) :
    g (R p x) = R (g p) (g x) := by
  suffices h : K (R (g p) (g x)) (g (R p x)) = K (R p x) (R p x) by
    exact (dist_eq_zero.mp ((K_inj h).trans (dist_self _))).symm
  have k (a b : ℍ) : K (g a) (g b) = K a b := by rw [K, hg.dist_eq, K]
  rw [rot, k, k, k, ← rot]

lemma reflect {f : ℝ → ℍ} (hf : Isometry f) (s t : ℝ) :
    R (f s) (f t) = f (2*s-t) := by
  suffices h : K (R (f s) (f t)) (f (2*s-t)) = K (f s) (f s) from
    dist_eq_zero.mp ((K_inj h).trans (dist_self _))
  rw [rot, lineK hf, lineK hf, lineK hf, lineK hf, sub_self, cosh_zero,
    show s - (2*s-t) = -(s-t) by ring, cosh_neg, show t - (2*s-t) = -(2*(s-t)) by ring,
    cosh_neg, cosh_two_mul]
  linarith [cosh_sq_sub_sinh_sq (s-t)]

-- An isometry fixing two points preserves the axial coordinate u and all
-- pairwise products of the perpendicular coordinate v. Its square fixes both.
lemma square {p q : ℍ} (hpq : p ≠ q) {g : ℍ → ℍ} (hg : Isometry g)
    (hp : g p = p) (hq : g q = q) (x : ℍ) : g (g x) = x := by
  let a := X p q
  let b := Y p q
  let u (z : ℍ) := a * X p z + b * Y p z
  let v (z : ℍ) := a * Y p z - b * X p z
  have kn (z w : ℍ) : K (g z) (g w) = K z w := by rw [K, hg.dist_eq, K]
  have kp (z : ℍ) : K p (g z) = K p z := by simpa only [hp] using kn p z
  have ku (z : ℍ) : u (g z) = u z := by
    have kq : K q (g z) = K q z := by simpa only [hq] using kn q z
    unfold u a b
    rw [gram, gram, kp, kq]
  have form (z w : ℍ) : u z * u w + v z * v w =
      (a^2 + b^2) * (K p z * K p w - K z w) := by
    rw [← gram]
    unfold u v
    ring
  have kv (z w : ℍ) : v (g z) * v (g w) = v z * v w := by
    have f := form (g z) (g w)
    rw [ku, ku, kp, kp, kn] at f
    linarith [form z w]
  have vv : v (g (g x)) = v x := by
    by_cases e : v (g x) = 0
    · have h := kv x x
      have i := kv (g x) (g x)
      rw [e] at h i
      simp only [mul_zero, eq_comm (a := (0 : ℝ)), mul_self_eq_zero] at h i
      exact i.trans h.symm
    · apply mul_left_cancel₀ e
      rw [kv, mul_comm]
  have uu := (ku (g x)).trans (ku x)
  have pos : 0 < a^2 + b^2 := by
    rw [show a^2 + b^2 = _ from radius p q]
    exact sq_pos_of_pos (sinh_pos_iff.mpr (dist_pos.mpr hpq))
  unfold u at uu
  unfold v at vv
  refine unique ?_ ?_ ((kp (g x)).trans (kp x))
  · apply mul_left_cancel₀ pos.ne'
    linear_combination a * uu - b * vv
  · apply mul_left_cancel₀ pos.ne'
    linear_combination b * uu + a * vv

lemma hr (p z : ℍ) : R p (R p z) = z := by
  have h : K (R p (R p z)) z = K z z := by
    rw [rot, show K p (R p z) = K p z from (opposite p z).choose_spec.1, rot]
    ring
  exact dist_eq_zero.mp ((K_inj h).trans (dist_self _))

-- Compare the deck transformation to the two half-turns that translate its axis.
-- The discrepancy fixes the axis, so it commutes with the turns and squares away.
lemma double {f : ℝ → ℍ} (hf : Isometry f) {g : ℍ → ℍ} (hg : Isometry g)
    {l : ℝ} (hl : 0 < l) (shift : ∀ t, g (f t) = f (t+l)) (x : ℍ) :
    g (g x) = R (f l) (R (f 0) x) := by
  let h := R (f 0) ∘ R (f (l/2)) ∘ g
  have hi : Isometry h := (isoR _).comp ((isoR _).comp hg)
  have fix (t : ℝ) : h (f t) = f t := by
    simp only [h, Function.comp_apply, shift, reflect hf]
    ring_nf
  have sq := square (hf.injective.ne hl.ne) hi (fix 0) (fix l) x
  have g_eq (z : ℍ) : g z = R (f (l/2)) (R (f 0) (h z)) := by
    simp only [h, Function.comp_apply, hr]
  rw [g_eq (g x), g_eq x, commute hi, commute hi, fix, fix, sq,
    commute (isoR _), reflect hf, show 2 * (l/2) - 0 = l by ring, hr]

lemma length_from_turns (p q : ℍ) (hne : p ≠ q) (g : S.G)
    (hg : ∀ x, g • x = R q (R p x)) :
    ∃ c : ClosedGeodesic S, c.length = 2 * dist p q := by
  obtain ⟨f, hf, h0, hd⟩ := through p q hne
  refine ⟨⟨f, hf, 2 * dist p q, mul_pos two_pos (dist_pos.mpr hne), g, ?_⟩, rfl⟩
  intro t
  rw [hg, ← h0, reflect hf, h0, ← hd, reflect hf, hd]
  ring_nf

def Shift (f : ℝ → ℍ) (l : ℝ) (g : S.G) := ∀ t, g • f t = f (t + l)

lemma shift_pow {f : ℝ → ℍ} {l : ℝ} {g : S.G} (h : Shift (S := S) f l g) (n : ℕ) :
    Shift (S := S) f (n*l) (g^n) := by
  intro t
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, h, Nat.cast_succ]
    ring_nf

-- The half-turns at the common point cancel, leaving a translation on the chord.
lemma crossed {f j : ℝ → ℍ} (hf : Isometry f) (hj : Isometry j)
    (h0 : f 0 = j 0) {l : ℝ} (hl : 0 < l) {a b : S.G}
    (ha : Shift (S := S) f l a) (hb : Shift (S := S) j l b) (hne : f l ≠ j l) :
    ∃ c : ClosedGeodesic S, c.length = 2 * dist (f l) (j l) := by
  apply length_from_turns _ _ hne (b * b * (a * a)⁻¹)
  intro x
  have da (y : ℍ) : (a * a) • y = R (f l) (R (f 0) y) := by
    rw [mul_smul]
    exact double hf (isometry_smul ℍ a) hl ha y
  have ia : (a * a)⁻¹ • x = R (f 0) (R (f l) x) := by
    apply (isometry_smul ℍ (a * a)).injective
    change (a * a) • ((a * a)⁻¹ • x) = (a * a) • _
    rw [smul_inv_smul, da, hr, hr]
  rw [mul_smul, ia, mul_smul, h0]
  exact (double hj (isometry_smul ℍ b) hl hb _).trans (by rw [hr])

lemma same_line {f j : ℝ → ℍ} (hf : Isometry f) (hj : Isometry j)
    (h0 : f 0 = j 0) (h1 : f 1 = j 1) : Set.range f = Set.range j := by
  suffices f = j by rw [this]
  funext t
  obtain ⟨ax, ay⟩ := along hf h0 t 1
  obtain ⟨bx, by'⟩ := along hj rfl t 1
  rw [h1] at ax ay
  have hs := (sinh_pos_iff.mpr one_pos).ne'
  apply unique (p := j 0)
  · exact mul_right_cancel₀ hs (ax.trans bx.symm)
  · exact mul_right_cancel₀ hs (ay.trans by'.symm)
  · rw [origin hj, ← h0, origin hf]

lemma chord {f j : ℝ → ℍ} (hf : Isometry f) (hj : Isometry j)
    (h0 : f 0 = j 0) (t : ℝ) :
    (X (j 0) (f t) - X (j 0) (j t))^2 + (Y (j 0) (f t) - Y (j 0) (j t))^2 =
      4 * sinh (dist (f t) (j t) / 2)^2 := by
  have hf' : K (j 0) (f t) = cosh t := by rw [← h0, origin hf]
  have h := gram (j 0) (f t) (j t)
  have a := gram (j 0) (f t) (f t)
  have b := gram (j 0) (j t) (j t)
  rw [hf', origin hj] at h
  rw [hf', K, dist_self, cosh_zero] at a
  rw [origin hj, K, dist_self, cosh_zero] at b
  have e := cosh_two_mul (dist (f t) (j t) / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at e
  unfold K at h
  linear_combination a + b - 2 * h + 2 * e +
    2 * cosh_sq_sub_sinh_sq (dist (f t) (j t) / 2)

-- The half-chord obeys the hyperbolic sine law with a constant strictly
-- between zero and one, since neither orientation gives coincident lines.
lemma angle {f j : ℝ → ℍ} (hf : Isometry f) (hj : Isometry j)
    (h0 : f 0 = j 0) (hne : Set.range f ≠ Set.range j) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ t : ℝ, 0 < t →
      sinh (dist (f t) (j t) / 2) = k * sinh t := by
  have hs : 0 < sinh 1 := sinh_pos_iff.mpr one_pos
  have nd : f 1 ≠ j 1 := fun h => hne (same_line hf hj h0 h)
  have dp := dist_pos.mpr nd
  refine ⟨sinh (dist (f 1) (j 1) / 2) / sinh 1, by positivity, ?_, ?_⟩
  · rw [div_lt_one hs, sinh_lt_sinh]
    have le : dist (f 1) (j 1) ≤ 2 := by
      have a := dist_triangle (f 1) (f 0) (j 1)
      rw [hf.dist_eq, h0, hj.dist_eq, Real.dist_eq, Real.dist_eq] at a
      norm_num at a
      exact a
    by_contra! hh
    have eq : dist (f 1) (j 1) = 2 := by linarith
    have he : j 1 = f (-1) := by
      have h : K (R (f 0) (f 1)) (j 1) = K (j 1) (j 1) := by
        rw [rot, origin hf, h0, origin hj, K, eq, K, dist_self, cosh_zero,
          show (2:ℝ) = 2 * 1 by norm_num, cosh_two_mul]
        linarith [cosh_sq_sub_sinh_sq 1]
      rw [reflect hf, show (2:ℝ)*0-1 = -1 by ring] at h
      exact (dist_eq_zero.mp ((K_inj h).trans (dist_self _))).symm
    apply hne
    let r := fun t : ℝ => f (-t)
    have hi : Isometry r := Isometry.of_dist_eq fun x y => by
      exact (hf.dist_eq _ _).trans (dist_neg_neg _ _)
    have hr : Set.range f = Set.range r := Set.ext fun x =>
      ⟨fun ⟨t, ht⟩ => ⟨-t, by simpa [r] using ht⟩, fun ⟨t, ht⟩ => ⟨-t, ht⟩⟩
    exact hr.trans (same_line hi hj (by simpa [r] using h0) he.symm)
  · intro t ht
    rw [div_mul_eq_mul_div, eq_div_iff hs.ne', ← sq_eq_sq₀ (by positivity) (by positivity)]
    obtain ⟨ax, ay⟩ := along hf h0 t 1
    obtain ⟨bx, by'⟩ := along hj rfl t 1
    have ex := congrArg (fun z => z^2) (congrArg₂ (· - ·) ax bx)
    have ey := congrArg (fun z => z^2) (congrArg₂ (· - ·) ay by')
    linear_combination (ex + ey - sinh 1 ^ 2 * chord hf hj h0 t +
      sinh t ^ 2 * chord hf hj h0 1) / 4

lemma bound {t d k : ℝ} (ht : 0 < t) (hk : 0 < k) (hk' : k < 1)
    (he : sinh d = k * sinh t) : 0 < t - d ∧ t - d ≤ 1 / k := by
  have st := sinh_pos_iff.mpr ht
  have sd : 0 < sinh d := by rw [he]; positivity
  have u : 0 < t - d := sub_pos.mpr (sinh_lt_sinh.mp
    (he.trans_lt (mul_lt_of_lt_one_left st hk')))
  refine ⟨u, (le_div_iff₀ hk).mpr ?_⟩
  have h : sinh d ≤ cosh d := by nlinarith [cosh_sq_sub_sinh_sq d, cosh_pos d]
  have h' := mul_le_mul_of_nonneg_left h (sinh_nonneg_iff.mpr u.le)
  have ha := sinh_add (t-d) d
  rw [sub_add_cancel] at ha
  apply le_of_mul_le_mul_right _ st
  rw [mul_assoc, ← he, one_mul]
  exact (mul_le_mul_of_nonneg_right (self_le_sinh_iff.mpr u.le) sd.le).trans
    (h'.trans (by linarith [mul_pos (cosh_pos (t-d)) sd]))

lemma defect_inj {t u d e k : ℝ} (hd : sinh d = k * sinh t)
    (he : sinh e = k * sinh u) (hp : 0 < t-d) (h : t-d = u-e) : t = u := by
  have a : sinh (t-(t-d)) = k * sinh t := by rwa [sub_sub_cancel]
  have b : sinh (u-(t-d)) = k * sinh u := by rwa [h, sub_sub_cancel]
  rw [sinh_sub] at a b
  have c : sinh (t-u) * sinh (t-d) = 0 := by
    rw [sinh_sub]
    linear_combination sinh u * a - sinh t * b
  exact sub_eq_zero.mp (sinh_eq_zero.mp ((mul_eq_zero.mp c).resolve_right
    (sinh_pos_iff.mpr hp).ne'))

lemma finite_values {r : ℕ → ℝ} {B : ℝ}
    (h : ∀ n, 0 ≤ r n ∧ r n ≤ B ∧ ∃ z : ℤ, r n = z) :
    ¬ Function.Injective r := by
  intro hi
  choose z hz using fun n => (h n).2.2
  obtain ⟨N, hn⟩ := exists_int_gt B
  have sub : Set.range z ⊆ Set.Icc (0 : ℤ) N := by
    rintro _ ⟨n, rfl⟩
    have a := (h n).1
    have b := ((h n).2.1.trans hn.le)
    rw [hz] at a b
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  apply (Set.infinite_range_of_injective (f := z) ?_) ((Set.finite_Icc _ _).subset sub)
  intro m n e
  apply hi
  rw [hz, hz, e]

-- Put t = (n+1)l and let d be half the chord length. Both 4t and 4d are
-- periods. Thus 4l(t-d) would give infinitely many distinct bounded integers.
lemma impossible {f j : ℝ → ℍ} (hf : Isometry f) (hj : Isometry j)
    (h0 : f 0 = j 0) (hne : Set.range f ≠ Set.range j)
    {l : ℝ} (hl : 0 < l) {a b : S.G}
    (ha : Shift (S := S) f l a) (hb : Shift (S := S) j l b)
    (sq : ∃ z : ℤ, l*l = z)
    (lat : ∀ c : ClosedGeodesic S, ∃ z : ℤ, c.length*l = z) : False := by
  obtain ⟨k, hk, hk', he⟩ := angle hf hj h0 hne
  let t (n : ℕ) : ℝ := (↑(n+1) : ℝ)*l
  let d (n : ℕ) := dist (f (t n)) (j (t n)) / 2
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have hd (n : ℕ) : sinh (d n) = k * sinh (t n) := he _ (ht n)
  have bd (n : ℕ) := bound (ht n) hk hk' (hd n)
  let r (n : ℕ) := 4 * l * (t n - d n)
  apply finite_values (r := r) (B := 4 * l * (1 / k))
  · intro n
    refine ⟨mul_nonneg (by positivity) (bd n).1.le,
      mul_le_mul_of_nonneg_left (bd n).2 (by positivity), ?_⟩
    have hpos : 0 < d n := sinh_pos_iff.mp (by
      rw [hd]; exact mul_pos hk (sinh_pos_iff.mpr (ht n)))
    have ne : f (t n) ≠ j (t n) := dist_pos.mp (by unfold d at hpos; linarith)
    obtain ⟨c, hc⟩ := crossed hf hj h0 (ht n) (shift_pow ha (n+1)) (shift_pow hb (n+1)) ne
    obtain ⟨z, hz⟩ := sq
    obtain ⟨w, hw⟩ := lat c
    refine ⟨4 * (↑(n+1) : ℤ) * z - w, ?_⟩
    rw [hc] at hw
    unfold r d t
    push_cast
    rw [← hz, ← hw]
    unfold t
    push_cast
    ring
  · intro m n h
    have e := mul_left_cancel₀ (show 4*l ≠ 0 by positivity) h
    have ie := defect_inj (hd m) (hd n) (bd m).1 e
    exact Nat.succ.inj (by exact_mod_cast mul_right_cancel₀ hl.ne' ie)

lemma range_shift (f : ℝ → ℍ) (s : ℝ) :
    Set.range (fun t => f (s + t)) = Set.range f :=
  Function.Surjective.range_comp (f := fun t => s + t)
    (fun t => ⟨t-s, by dsimp; ring⟩) f

def hit (a b : ClosedGeodesic S) (s t : ℝ) : Prop :=
  ∃ g : S.G, a.lift s = g • b.lift t ∧
    Set.range a.lift ≠ (fun z : ℍ => g • z) '' Set.range b.lift

lemma image_deck (b : ClosedGeodesic S) (g : S.G) :
    (fun z : ℍ => (g*b.deck) • z) '' Set.range b.lift =
    (fun z : ℍ => g • z) '' Set.range b.lift := by
  have h : (fun z : ℍ => b.deck • z) '' Set.range b.lift = Set.range b.lift := by
    rw [← Set.range_comp]
    simp only [Function.comp_def, b.deck_smul, ← add_comm b.length]
    exact range_shift b.lift b.length
  simp only [mul_smul]
  exact (Set.image_image _ _ _).symm.trans (by rw [h])

lemma hit_period (a b : ClosedGeodesic S) (s t : ℝ) :
    hit a b s (t + b.length) ↔ hit a b s t := by
  constructor
  · rintro ⟨g, he, hn⟩
    exact ⟨g*b.deck, by rw [mul_smul, b.deck_smul, he], by rw [image_deck]; exact hn⟩
  · rintro ⟨g, he, hn⟩
    refine ⟨g*b.deck⁻¹, ?_, ?_⟩
    · rw [← b.deck_smul, mul_smul, inv_smul_smul, he]
    · rw [← image_deck b (g*b.deck⁻¹), inv_mul_cancel_right]
      exact hn

def twice (b : ClosedGeodesic S) : ClosedGeodesic S where
  lift := b.lift
  unitSpeed := b.unitSpeed
  length := 2*b.length
  length_pos := mul_pos two_pos b.length_pos
  deck := b.deck * b.deck
  deck_smul t := by rw [mul_smul, b.deck_smul, b.deck_smul]; ring_nf

-- Split the doubled period before converting extended cardinality to ncard.
lemma count_twice (a b : ClosedGeodesic S) :
    intersectionNumber a (twice b) = 2 * intersectionNumber a b := by
  let F (p : ℝ × ℝ) := (p.1, p.2 + b.length)
  have hf : Function.Injective F := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    simpa [F] using h
  have hd : Disjoint (crossings a b) (F '' crossings a b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨_, h⟩, _⟩ ⟨p, ⟨_, ⟨k, _⟩, _⟩, rfl⟩
    dsimp [F] at h
    linarith
  have he : crossings a (twice b) = crossings a b ∪ F '' crossings a b := by
    ext ⟨s,t⟩
    change (s ∈ Set.Ico 0 a.length ∧ t ∈ Set.Ico 0 (2*b.length) ∧ hit a b s t) ↔ _
    constructor
    · rintro ⟨hs, ⟨h0,h2⟩, ht⟩
      by_cases h : t < b.length
      · exact Or.inl ⟨hs, ⟨h0,h⟩, ht⟩
      right
      refine ⟨(s, t-b.length), ⟨hs, ⟨sub_nonneg.mpr (le_of_not_gt h), ?_⟩,
        (hit_period a b s _).mp ?_⟩, ?_⟩
      · dsimp; linarith
      · simpa using ht
      · simp [F]
    · rintro (⟨hs, ⟨h0,h2⟩, ht⟩ | ⟨⟨u,v⟩, ⟨hs, ⟨h0,h2⟩, ht⟩, e⟩)
      · exact ⟨hs, ⟨h0, by dsimp at h2; linarith [b.length_pos]⟩, ht⟩
      · simp only [F, Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        exact ⟨hs, ⟨add_nonneg h0 b.length_pos.le, by dsimp at h2; linarith⟩,
          (hit_period a b u v).mpr ht⟩
  unfold intersectionNumber Set.ncard
  rw [he, Set.encard_union_eq hd, hf.encard_image, ← two_mul, ENat.toNat_mul]
  simp

-- A uniform error bound survives arbitrary doubling only if the error vanishes.
lemma exact_length (a : ClosedGeodesic S)
    (h : ∀ b : ClosedGeodesic S, dist b.length (intersectionNumber a b / a.length) < 1)
    (b : ClosedGeodesic S) : b.length * a.length = intersectionNumber a b := by
  let E (c : ClosedGeodesic S) := dist c.length (intersectionNumber a c / a.length)
  have mul (c : ClosedGeodesic S) : E (twice c) = 2 * E c := by
    unfold E
    rw [count_twice, Real.dist_eq, Real.dist_eq, show (twice c).length = 2*c.length from rfl,
      mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos two_pos]
  have small (n : ℕ) (c : ClosedGeodesic S) : (n:ℝ) * E c < 1 := by
    induction n generalizing c with
    | zero => simp
    | succ n ih =>
      by_cases hn : n = 0
      · simpa [hn, E] using h c
      have m := ih (twice c)
      rw [mul] at m
      have e : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      rw [Nat.cast_succ]
      nlinarith [show 0 ≤ E c from dist_nonneg]
  have ez : E b = 0 := by
    by_contra ne
    have hp : 0 < E b := lt_of_le_of_ne dist_nonneg (Ne.symm ne)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / E b)
    exact (small n b).not_ge ((div_lt_iff₀ hp).mp hn).le
  exact (eq_div_iff a.length_pos.ne').mp (dist_eq_zero.mp ez)

lemma contradiction_of_exact (a : ClosedGeodesic S)
    (h : ∀ b : ClosedGeodesic S, b.length * a.length = intersectionNumber a b) : False := by
  have lat (b : ClosedGeodesic S) : ∃ z : ℤ, b.length * a.length = z :=
    ⟨(crossings a b).ncard, by simpa [intersectionNumber] using h b⟩
  have hn : (crossings a a).ncard ≠ 0 := by
    intro e
    have ha := h a
    rw [intersectionNumber, e, Nat.cast_zero] at ha
    exact (mul_pos a.length_pos a.length_pos).ne' ha
  obtain ⟨⟨s,t⟩, _, _, g, he, hne⟩ := Set.nonempty_of_ncard_ne_zero hn
  let f := fun u => a.lift (s + u)
  let j := fun u => g • a.lift (t + u)
  have hf : Isometry f := a.unitSpeed.comp (isometry_add_left s)
  have hj : Isometry j := (isometry_smul ℍ g).comp (a.unitSpeed.comp (isometry_add_left t))
  have h0 : f 0 = j 0 := by simpa [f,j] using he
  have diff : Set.range f ≠ Set.range j := by
    change Set.range (fun u => a.lift (s + u)) ≠
      Set.range ((fun z : ℍ => g • z) ∘ fun u => a.lift (t + u))
    rw [Set.range_comp, range_shift, range_shift]
    exact hne
  have ha : Shift (S := S) f a.length a.deck := by
    intro u
    rw [show f u = a.lift (s + u) from rfl, a.deck_smul, add_assoc]
  have hb : Shift (S := S) j a.length (g * a.deck * g⁻¹) := by
    intro u
    unfold j
    rw [mul_smul, inv_smul_smul, mul_smul, a.deck_smul, add_assoc]
  exact impossible hf hj h0 diff a.length_pos ha hb (lat a) lat

end Lines

theorem OMA.solution : type_of% @OMA.S_mo_230676.main := by
  rintro S ⟨γ, _, _, hu⟩
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hu 1 one_pos).exists
  exact Lines.contradiction_of_exact (γ n) (Lines.exact_length (γ n) hn)

