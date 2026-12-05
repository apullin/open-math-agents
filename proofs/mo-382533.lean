import OMAStatements.S_mo_382533

/-!
Packing cylinders in a sphere: Phase transition?
Credit: @apullin

At length √2, scale the ball to radius √2 and the cylinder length to 2.
The counterexample uses one vertical bundle and two small tilted bundles.
The available cross sections have strictly more total area than the disk
for a parallel bundle. To compare counts, cover the disk by a square grid
and copy an optimal pattern for one square into more, slightly larger
squares inside the new cross sections. The size difference gives room
between copies, and the radius can be chosen arbitrarily small.
-/

namespace CylinderPacking

open OMA.S_mo_382533

noncomputable def axial (u x : Space) : ℝ := inner ℝ x u

noncomputable def transverse (u x : Space) : Space := x - axial u x • u

lemma axial_self {u : Space} (hu : ‖u‖ = 1) : axial u u = 1 := by
  simp [axial, hu]

lemma axial_add (u x y : Space) : axial u (x + y) = axial u x + axial u y :=
  inner_add_left x y u

lemma axial_sub (u x y : Space) : axial u (x - y) = axial u x - axial u y :=
  inner_sub_left x y u

lemma axial_smul (u x : Space) (a : ℝ) : axial u (a • x) = a * axial u x :=
  real_inner_smul_left x u a

lemma axial_transverse {u : Space} (hu : ‖u‖ = 1) (x : Space) :
    axial u (transverse u x) = 0 := by
  simp [transverse, axial_sub, axial_smul, axial_self hu]

lemma transverse_sub (u x y : Space) :
    transverse u (x - y) = transverse u x - transverse u y := by
  rw [transverse, axial_sub, sub_smul]
  unfold transverse
  abel

lemma transverse_add (u x y : Space) :
    transverse u (x + y) = transverse u x + transverse u y := by
  rw [transverse, axial_add, add_smul]
  unfold transverse
  abel

lemma transverse_smul (u x : Space) (a : ℝ) :
    transverse u (a • x) = a • transverse u x := by
  rw [transverse, axial_smul, mul_smul]
  change a • x - a • (axial u x • u) = a • (x - axial u x • u)
  rw [smul_sub]

lemma transverse_axis {u : Space} (hu : ‖u‖ = 1) (a : ℝ) :
    transverse u (a • u) = 0 := by
  simp [transverse, axial_smul, axial_self hu]

lemma orthogonal_norm_sq {u p : Space} (hu : ‖u‖ = 1)
    (hp : axial u p = 0) (t : ℝ) : ‖p + t • u‖ ^ 2 = ‖p‖ ^ 2 + t ^ 2 := by
  have horth : inner ℝ p (t • u) = 0 := by
    rw [real_inner_smul_right]
    exact mul_eq_zero_of_right t hp
  simpa [pow_two, norm_smul, hu, Real.norm_eq_abs, abs_mul_abs_self] using
    norm_add_sq_eq_norm_sq_add_norm_sq_real horth

lemma mem_of_offsets {l r : ℝ} {c u p : Space} {t : ℝ}
    (hu : ‖u‖ = 1) (hp : axial u p = 0) (ht : |t| ≤ l / 2) (hr : ‖p‖ ≤ r) :
    c + (p + t • u) ∈ cylinder l r c u := by
  change |axial u (c + (p + t • u) - c)| ≤ l / 2 ∧
    ‖transverse u (c + (p + t • u) - c)‖ ≤ r
  simpa [axial_add, axial_smul, axial_self hu, hp, transverse_add, transverse_axis hu,
    show transverse u p = p by simp [transverse, hp]] using And.intro ht hr

lemma interior_of_strict {l r : ℝ} {c u x : Space}
    (ht : |axial u (x - c)| < l / 2) (hr : ‖transverse u (x - c)‖ < r) :
    x ∈ interior (cylinder l r c u) := by
  let U : Set Space := {y | |axial u (y - c)| < l / 2 ∧ ‖transverse u (y - c)‖ < r}
  have h₁ : Continuous (fun y : Space => |axial u (y - c)|) := by
    unfold axial
    fun_prop
  have h₂ : Continuous (fun y : Space => ‖transverse u (y - c)‖) := by
    unfold transverse axial
    fun_prop
  have ho : IsOpen U :=
    (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)
  have hs : U ⊆ cylinder l r c u := fun _ hy => ⟨hy.1.le, hy.2.le⟩
  exact interior_maximal hs ho ⟨ht, hr⟩

lemma axial_center_bound_of_fit {R l r : ℝ} {c u : Space} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hu : ‖u‖ = 1) (hfit : cylinder l r c u ⊆ Metric.closedBall 0 R) :
    |axial u c| + l / 2 ≤ R := by
  let t := if 0 ≤ axial u c then l / 2 else -(l / 2)
  have hh : 0 ≤ l / 2 := by linarith
  have ht : |t| = l / 2 := by unfold t; split <;> simp [abs_of_nonneg hh]
  have ht' : |axial u c + t| = |axial u c| + l / 2 := by
    unfold t
    split_ifs with h
    · rw [abs_of_nonneg (add_nonneg h hh), abs_of_nonneg h]
    · rw [abs_of_nonpos (by linarith), abs_of_neg (lt_of_not_ge h)]
      ring
  have hx : c + (0 + t • u) ∈ cylinder l r c u :=
    mem_of_offsets hu (by simp [axial]) ht.le (by simpa using hr)
  have hb : ‖c + (0 + t • u)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hfit hx
  calc
    |axial u c| + l / 2 = |inner ℝ (c + (0 + t • u)) u| := by
      change _ = |axial u (c + (0 + t • u))|
      simpa [axial_add, axial_smul, axial_self hu] using ht'.symm
    _ ≤ ‖c + (0 + t • u)‖ := by
      simpa [hu] using abs_real_inner_le_norm (c + (0 + t • u)) u
    _ ≤ R := hb

lemma normSq_decomp {u x : Space} (hu : ‖u‖ = 1) :
    ‖x‖ ^ 2 = ‖transverse u x‖ ^ 2 + axial u x ^ 2 := by
  have h := orthogonal_norm_sq hu (axial_transverse hu x) (axial u x)
  simpa [transverse] using h

lemma pair_separated {R l r : ℝ} {c d u : Space} (hRl : R < l) (hl : 0 ≤ l)
    (hr : 0 ≤ r) (hu : ‖u‖ = 1)
    (hc : cylinder l r c u ⊆ Metric.closedBall 0 R)
    (hd : cylinder l r d u ⊆ Metric.closedBall 0 R)
    (hdis : Disjoint (interior (cylinder l r c u)) (interior (cylinder l r d u))) :
    2 * r ≤ ‖transverse u c - transverse u d‖ := by
  by_contra! hlt
  let p := (1 / 2 : ℝ) • (transverse u c + transverse u d)
  have hp : axial u p = 0 := by simp [p, axial_add, axial_smul, axial_transverse hu]
  have hpc : p - transverse u c =
      (- (1 / 2 : ℝ)) • (transverse u c - transverse u d) := by
    dsimp [p]
    module
  have hpd : p - transverse u d =
      (1 / 2 : ℝ) • (transverse u c - transverse u d) := by
    dsimp [p]
    module
  have ht (x : Space) (hx : cylinder l r x u ⊆ Metric.closedBall 0 R) :
      |axial u (p - x)| < l / 2 := by
    rw [axial_sub, hp, zero_sub, abs_neg]
    linarith [axial_center_bound_of_fit hl hr hu hx]
  have hp' : transverse u p = p := by simp [transverse, hp]
  have hp₁ : p ∈ interior (cylinder l r c u) := by
    apply interior_of_strict (ht c hc)
    rw [transverse_sub, hp', hpc, norm_smul, Real.norm_eq_abs]
    norm_num
    linarith
  have hp₂ : p ∈ interior (cylinder l r d u) := by
    apply interior_of_strict (ht d hd)
    rw [transverse_sub, hp', hpd, norm_smul, Real.norm_eq_abs]
    norm_num
    linarith
  exact Set.disjoint_left.mp hdis hp₁ hp₂

lemma cylinder_fit_of_bound {R l r : ℝ} {c u : Space}
    (hR : 0 ≤ R) (hu : ‖u‖ = 1)
    (hbound : (‖transverse u c‖ + r) ^ 2 + (|axial u c| + l / 2) ^ 2 ≤ R ^ 2) :
    cylinder l r c u ⊆ Metric.closedBall 0 R := by
  intro x hx
  change |axial u (x - c)| ≤ l / 2 ∧ ‖transverse u (x - c)‖ ≤ r at hx
  have ha : |axial u x| ≤ |axial u c| + l / 2 := by
    have h := abs_add_le (axial u c) (axial u (x - c))
    rw [← axial_add, add_sub_cancel] at h
    linarith [hx.1]
  have hnorm : ‖transverse u x‖ ≤ ‖transverse u c‖ + r := by
    have h := norm_add_le (transverse u c) (transverse u (x - c))
    rw [← transverse_add, add_sub_cancel] at h
    linarith [hx.2]
  have hs₁ := mul_self_le_mul_self (norm_nonneg _) hnorm
  have hs₂ := mul_self_le_mul_self (abs_nonneg _) ha
  rw [abs_mul_abs_self] at hs₂
  have hnorm₂ := normSq_decomp hu (x := x)
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  by_contra! hh
  nlinarith [mul_self_lt_mul_self hR hh]

lemma radial_strict_of_interior {l r : ℝ} {c u x : Space} (hu : ‖u‖ = 1) (hr : 0 < r)
    (hx : x ∈ interior (cylinder l r c u)) : ‖transverse u (x - c)‖ < r := by
  have hx' : x ∈ cylinder l r c u := interior_subset hx
  change |axial u (x - c)| ≤ l / 2 ∧ ‖transverse u (x - c)‖ ≤ r at hx'
  by_contra! h
  let v := transverse u (x - c)
  have hv : ‖v‖ = r := le_antisymm hx'.2 h
  obtain ⟨ε, hε, hsub⟩ :=
    Metric.isOpen_iff.mp isOpen_interior x hx
  let a := ε / (2 * r)
  have ha : 0 < a := by dsimp [a]; positivity
  let y := x + a • v
  have hy : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖x + a • v - x‖ < ε
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hv]
    have he : a * r = ε / 2 := by dsimp [a]; field_simp
    linarith
  have hys := interior_subset (hsub hy)
  change |axial u (y - c)| ≤ l / 2 ∧ ‖transverse u (y - c)‖ ≤ r at hys
  have hh : transverse u (y - c) = (1 + a) • v := by
    have hyc : y - c = (x - c) + a • v := by dsimp [y]; abel
    rw [hyc, transverse_add, transverse_smul]
    have hv' : transverse u v = v := by
      have hzero : axial u v = 0 := axial_transverse hu (x - c)
      simp [transverse, hzero]
    rw [hv', add_smul, one_smul]
  have hbad := hys.2
  rw [hh, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < 1 + a by linarith), hv] at hbad
  nlinarith [mul_pos ha hr]

lemma disjoint_of_pair_separated {l r : ℝ} {c d u : Space} (hr : 0 < r)
    (hu : ‖u‖ = 1) (hsep : 2 * r ≤ ‖transverse u c - transverse u d‖) :
    Disjoint (interior (cylinder l r c u)) (interior (cylinder l r d u)) := by
  apply Set.disjoint_left.mpr
  intro x hxc hxd
  have hc := radial_strict_of_interior hu hr hxc
  have hd := radial_strict_of_interior hu hr hxd
  rw [transverse_sub] at hc hd
  have ht := norm_add_le (transverse u c - transverse u x) (transverse u x - transverse u d)
  rw [sub_add_sub_cancel] at ht
  rw [norm_sub_rev] at hc
  linarith

noncomputable def complementBasis {u : Space} (hu : ‖u‖ = 1) :
    OrthonormalBasis (Fin 2) ℝ ↥(ℝ ∙ u)ᗮ := by
  letI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  have hne : u ≠ 0 := by
    intro h
    simp [h] at hu
  exact OrthonormalBasis.fromOrthogonalSpanSingleton 2 hne

end CylinderPacking
noncomputable section
namespace CylinderPacking

open OMA.S_mo_382533

abbrev Plane := ℝ × ℝ

def sepSq (p q : Plane) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

noncomputable def xyz (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

@[simp] lemma xyz_0 (x y z : ℝ) : (xyz x y z).ofLp 0 = x := rfl
@[simp] lemma xyz_1 (x y z : ℝ) : (xyz x y z).ofLp 1 = y := rfl
@[simp] lemma xyz_2 (x y z : ℝ) : (xyz x y z).ofLp 2 = z := rfl

@[simp] lemma xyz_sub (x y z x' y' z' : ℝ) :
    xyz x y z - xyz x' y' z' = xyz (x - x') (y - y') (z - z') := by
  ext i
  fin_cases i <;> rfl

lemma xyz_eta (v : Space) : xyz (v.ofLp 0) (v.ofLp 1) (v.ofLp 2) = v := by
  ext i
  fin_cases i <;> rfl

lemma norm_xyz_sq (x y z : ℝ) : ‖xyz x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_coords_sq (v : Space) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 := by
  conv_lhs => rw [← xyz_eta v]
  exact norm_xyz_sq _ _ _

lemma axial_xyz (x y z : ℝ) (v : Space) :
    axial (xyz x y z) v = x * v.ofLp 0 + y * v.ofLp 1 + z * v.ofLp 2 := by
  rw [axial, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp

noncomputable def ez : Space := xyz 0 0 1

lemma ez_unit : ‖ez‖ = 1 := by
  have h := norm_xyz_sq 0 0 1
  change ‖ez‖ ^ 2 = _ at h
  nlinarith [norm_nonneg ez]

@[simp] lemma axial_ez (v : Space) : axial ez v = v.ofLp 2 := by simp [ez, axial_xyz]

@[simp] lemma transverse_ez_xyz (x y z : ℝ) :
    transverse ez (xyz x y z) = xyz x y 0 := by
  unfold transverse
  rw [axial_ez, xyz_2]
  ext i
  fin_cases i <;> simp [ez]

lemma cylinder_ez_iff (r x y z : ℝ) (v : Space) :
    v ∈ cylinder 2 r (xyz x y z) ez ↔
      |v.ofLp 2 - z| ≤ 1 ∧ ‖xyz (v.ofLp 0 - x) (v.ofLp 1 - y) 0‖ ≤ r := by
  change |axial ez (v - xyz x y z)| ≤ 2 / 2 ∧
    ‖transverse ez (v - xyz x y z)‖ ≤ r ↔ _
  rw [← xyz_eta v, xyz_sub, axial_ez, transverse_ez_xyz]
  norm_num

-- In the rescaled ball, the two small bundles use opposite local frames.
-- The first rotation makes their horizontal strips overlap near the rim;
-- the second gives their ends clearance from the large vertical bundle.
def d : ℝ := 1 / 10000
def tilt : ℝ := 20 * d ^ 2
def hinge : ℝ := 1 - d / 2
def cut : ℝ := 1 - d - 50 * d ^ 2
def plumeWidth : ℝ := d ^ 2 / 2
def wide : ℝ := plumeWidth + d ^ 3
def pLow : ℝ := 1 - d
def pHigh : ℝ := 1 - 5 * d ^ 2

noncomputable def mkCos : ℝ := (Real.sqrt (1 + d ^ 2))⁻¹
noncomputable def tiltCos : ℝ := Real.sqrt (1 - tilt ^ 2)

lemma mkCos_pos : 0 < mkCos := by unfold mkCos; positivity

lemma mkCos_sq : mkCos ^ 2 * (1 + d ^ 2) = 1 := by
  have h : 0 < 1 + d ^ 2 := by positivity
  unfold mkCos
  rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

lemma mkCos_le : mkCos ≤ 1 := by
  have h : (1 : ℝ) ≤ Real.sqrt (1 + d ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg d]
  simpa [mkCos] using inv_le_inv₀ (lt_of_lt_of_le zero_lt_one h) zero_lt_one |>.mpr h

lemma mkCos_lower : 1 - d ^ 2 ≤ mkCos := by
  have hh : (1 - d ^ 2) ^ 2 * (1 + d ^ 2) ≤ (1 : ℝ) := by norm_num [d]
  have hpos : 0 < 1 + d ^ 2 := by positivity
  have hs : (1 - d ^ 2) ^ 2 ≤ mkCos ^ 2 := by
    apply (le_of_mul_le_mul_right ?_ hpos)
    simpa only [mkCos_sq] using hh
  by_contra! h
  exact (not_lt_of_ge hs) (by
    nlinarith [mul_self_lt_mul_self mkCos_pos.le h])

lemma tiltCos_pos : 0 < tiltCos := by
  apply Real.sqrt_pos.2
  norm_num [tilt, d]

lemma tiltCos_sq : tiltCos ^ 2 = 1 - tilt ^ 2 := by
  exact Real.sq_sqrt (by norm_num [tilt, d])

lemma tiltCos_le : tiltCos ≤ 1 := by
  by_contra! h
  nlinarith [tiltCos_sq, sq_nonneg tilt, mul_self_lt_mul_self zero_le_one h]

def Sign (q : ℝ) : Prop := q = 1 ∨ q = -1

lemma sign_sq {q : ℝ} (hq : Sign q) : q ^ 2 = 1 := by
  rcases hq with (rfl | rfl) <;> norm_num

lemma sign_abs {q : ℝ} (hq : Sign q) : |q| = 1 := by
  rcases hq with (rfl | rfl) <;> norm_num

noncomputable def X (q : ℝ) (v : Space) : ℝ :=
  mkCos * (v.ofLp 0 + d * q * v.ofLp 1)

noncomputable def Y (q : ℝ) (v : Space) : ℝ :=
  mkCos * (q * v.ofLp 1 - d * v.ofLp 0)

def Z (q : ℝ) (v : Space) : ℝ := q * v.ofLp 2

noncomputable def T (q : ℝ) (v : Space) : ℝ := tiltCos * X q v - tilt * Z q v
noncomputable def P (q : ℝ) (v : Space) : ℝ := tilt * X q v + tiltCos * Z q v

lemma X_eq_TP (q : ℝ) (v : Space) : X q v = tilt * P q v + tiltCos * T q v := by
  dsimp [P, T]
  linear_combination -(X q v) * tiltCos_sq

lemma XY_sq {q : ℝ} (hq : Sign q) (v : Space) :
    X q v ^ 2 + Y q v ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rcases hq with (rfl | rfl) <;>
    (dsimp [X, Y]; linear_combination (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) * mkCos_sq)

lemma XYZ_sq {q : ℝ} (hq : Sign q) (v : Space) :
    X q v ^ 2 + Y q v ^ 2 + Z q v ^ 2 = ‖v‖ ^ 2 := by
  rw [XY_sq hq, norm_coords_sq]
  rcases hq with (rfl | rfl) <;> simp [Z]

lemma TPY_sq {q : ℝ} (hq : Sign q) (v : Space) :
    T q v ^ 2 + P q v ^ 2 + Y q v ^ 2 = ‖v‖ ^ 2 := by
  rw [← XYZ_sq hq]
  dsimp only [T, P]
  linear_combination (X q v ^ 2 + Z q v ^ 2) * tiltCos_sq

noncomputable def minorAxis (q : ℝ) : Space :=
  xyz (mkCos * tiltCos) (q * d * mkCos * tiltCos) (-q * tilt)

lemma axial_minor (q : ℝ) (v : Space) : axial (minorAxis q) v = T q v := by
  rw [minorAxis, axial_xyz]
  unfold T X Z
  ring

lemma minorAxis_unit {q : ℝ} (hq : Sign q) : ‖minorAxis q‖ = 1 := by
  have h : ‖minorAxis q‖ ^ 2 = 1 := by
    rcases hq with (rfl | rfl) <;>
      (rw [minorAxis, norm_xyz_sq]; linear_combination tiltCos ^ 2 * mkCos_sq + tiltCos_sq)
  nlinarith [norm_nonneg (minorAxis q)]

noncomputable def fromLocal (q X' Y' Z' : ℝ) : Space :=
  xyz (mkCos * (X' - d * Y')) (q * mkCos * (d * X' + Y')) (q * Z')

lemma X_fromLocal {q : ℝ} (hq : Sign q) (x y z : ℝ) :
    X q (fromLocal q x y z) = x := by
  rcases hq with (rfl | rfl) <;>
    (simp only [X, fromLocal, xyz_0, xyz_1]; linear_combination x * mkCos_sq)

lemma Y_fromLocal {q : ℝ} (hq : Sign q) (x y z : ℝ) :
    Y q (fromLocal q x y z) = y := by
  rcases hq with (rfl | rfl) <;>
    (simp only [Y, fromLocal, xyz_0, xyz_1]; linear_combination y * mkCos_sq)

lemma Z_fromLocal {q : ℝ} (hq : Sign q) (x y z : ℝ) :
    Z q (fromLocal q x y z) = z := by
  simp only [Z, fromLocal, xyz_2]
  linear_combination z * sign_sq hq

def tCenter (p : ℝ) : ℝ := 1 - p - 5 * d ^ 2

noncomputable def minorCenter (q : ℝ) (b : Plane) : Space :=
  fromLocal q (tilt * b.2 + tiltCos * tCenter b.2) b.1
    (tiltCos * b.2 - tilt * tCenter b.2)

lemma minorCenter_coord {q : ℝ} (hq : Sign q) (b : Plane) :
    T q (minorCenter q b) = tCenter b.2 ∧ P q (minorCenter q b) = b.2 ∧
      Y q (minorCenter q b) = b.1 := by
  unfold minorCenter
  refine ⟨?_, ?_, Y_fromLocal hq ..⟩
  · rw [T, X_fromLocal hq, Z_fromLocal hq]
    linear_combination tCenter b.2 * tiltCos_sq
  · rw [P, X_fromLocal hq, Z_fromLocal hq]
    linear_combination b.2 * tiltCos_sq

lemma X_sub (q : ℝ) (x y : Space) : X q (x - y) = X q x - X q y := by
  simp only [X, WithLp.ofLp_sub, Pi.sub_apply]
  ring

lemma Y_sub (q : ℝ) (x y : Space) : Y q (x - y) = Y q x - Y q y := by
  simp only [Y, WithLp.ofLp_sub, Pi.sub_apply]
  ring

lemma Z_sub (q : ℝ) (x y : Space) : Z q (x - y) = Z q x - Z q y := by
  simp only [Z, WithLp.ofLp_sub, Pi.sub_apply]
  ring

lemma P_sub (q : ℝ) (x y : Space) : P q (x - y) = P q x - P q y := by
  simp only [P, X_sub, Z_sub]
  ring

lemma minor_transverse_sq {q : ℝ} (hq : Sign q) (v : Space) :
    ‖transverse (minorAxis q) v‖ ^ 2 = P q v ^ 2 + Y q v ^ 2 := by
  have h := normSq_decomp (minorAxis_unit hq) (x := v)
  rw [axial_minor] at h
  linarith [TPY_sq hq v]

lemma axis_minor_cylinder_iff {q : ℝ} (hq : Sign q) (r : ℝ) (b : Plane) (v : Space) :
    v ∈ cylinder 2 r (minorCenter q b) (minorAxis q) ↔
      |T q v - tCenter b.2| ≤ 1 ∧
        ‖transverse (minorAxis q) (v - minorCenter q b)‖ ≤ r := by
  change |axial (minorAxis q) (v - minorCenter q b)| ≤ 2 / 2 ∧
    ‖transverse (minorAxis q) (v - minorCenter q b)‖ ≤ r ↔ _
  rw [axial_sub, axial_minor, axial_minor, (minorCenter_coord hq b).1]
  norm_num

lemma axis_minor_cylinder_sq {q : ℝ} (hq : Sign q) {r : ℝ} {b : Plane} {v : Space}
    (hv : v ∈ cylinder 2 r (minorCenter q b) (minorAxis q)) :
    |T q v - tCenter b.2| ≤ 1 ∧
      (P q v - b.2) ^ 2 + (Y q v - b.1) ^ 2 ≤ r ^ 2 := by
  obtain ⟨ht, hr⟩ := (axis_minor_cylinder_iff hq r b v).mp hv
  refine ⟨ht, ?_⟩
  have h := mul_self_le_mul_self (norm_nonneg _) hr
  rw [← pow_two, ← pow_two, minor_transverse_sq hq, P_sub, Y_sub,
    (minorCenter_coord hq b).2.1, (minorCenter_coord hq b).2.2] at h
  exact h

lemma sq_sum_bounds {x y r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 ≤ r ^ 2) :
    |x| ≤ r ∧ |y| ≤ r := by
  constructor
  · by_contra! h'
    have ht := mul_self_lt_mul_self hr h'
    rw [abs_mul_abs_self] at ht
    nlinarith [sq_nonneg y]
  · by_contra! h'
    have ht := mul_self_lt_mul_self hr h'
    rw [abs_mul_abs_self] at ht
    nlinarith [sq_nonneg x]

def disk (R : ℝ) : Set Plane := {b | b.1 ^ 2 + b.2 ^ 2 < R ^ 2}
def closedDisk (R : ℝ) : Set Plane := {b | b.1 ^ 2 + b.2 ^ 2 ≤ R ^ 2}

def badStrip (q : ℝ) : Set Plane := {b | |q * b.2 - d * (b.1 - hinge)| ≤ wide}

def blocked : Set Plane :=
  {b | cut ≤ b.1} ∩ (badStrip 1 ∪ badStrip (-1))

-- Remove only the right ends of the two strips from the vertical center disk.
def majorDomain : Set Plane := disk 1 \ blocked

noncomputable def minorDomain : Set Plane :=
  Set.Ioo (mkCos * (-d * hinge - plumeWidth)) (mkCos * (-d * hinge + plumeWidth)) ×ˢ
    Set.Ioo pLow pHigh

lemma minorDomain_bounds {b : Plane} (hb : b ∈ minorDomain) :
    |b.1 + mkCos * (d * hinge)| < mkCos * plumeWidth ∧
      |b.1| ≤ d ∧ pLow < b.2 ∧ b.2 < pHigh := by
  have h0 : 0 ≤ mkCos := mkCos_pos.le
  have h1 := mkCos_le
  obtain ⟨⟨hlo, hhi⟩, hpl, hph⟩ := hb
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨?_, ?_⟩, hpl, hph⟩
  · norm_num [hinge, plumeWidth, d] at hlo ⊢
    linarith
  · norm_num [hinge, plumeWidth, d] at hhi ⊢
    linarith

lemma major_not_both {b : Plane} (hb : b ∈ majorDomain) :
    ¬ (b ∈ badStrip 1 ∧ b ∈ badStrip (-1)) := by
  rintro ⟨h₁, h₂⟩
  have ht : cut ≤ b.1 := by
    change |1 * b.2 - d * (b.1 - hinge)| ≤ wide at h₁
    change |(-1) * b.2 - d * (b.1 - hinge)| ≤ wide at h₂
    have t₁ := (abs_le.mp h₁).2
    have t₂ := (abs_le.mp h₂).2
    norm_num [cut, wide, plumeWidth, hinge, d] at t₁ t₂ ⊢
    linarith
  exact hb.2 ⟨ht, Or.inl h₁⟩

lemma minor_fit {q r : ℝ} (hq : Sign q) (hr : 0 ≤ r) (hr' : r ≤ d ^ 4)
    {b : Plane} (hb : b ∈ minorDomain) :
    cylinder 2 r (minorCenter q b) (minorAxis q) ⊆ Metric.closedBall 0 (Real.sqrt 2) := by
  obtain ⟨-, hb₁, hlo, hhi⟩ := minorDomain_bounds hb
  intro v hv
  obtain ⟨ht, htp⟩ := axis_minor_cylinder_sq hq hv
  obtain ⟨hp, hy⟩ := sq_sum_bounds hr htp
  have ht' : |T q v| ≤ 2 - b.2 - 5 * d ^ 2 := by
    have t := abs_le.mp ht
    apply abs_le.mpr
    dsimp [tCenter] at t
    dsimp [pHigh] at hhi
    constructor <;> linarith
  have hp' : |P q v| ≤ b.2 + r := by
    have h := abs_le.mp hp
    have : 0 ≤ b.2 := by norm_num [pLow, d] at hlo; linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy' : |Y q v| ≤ d + r := by
    have h₁ := abs_le.mp hy
    have h₂ := abs_le.mp hb₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hT := sq_le_sq' (abs_le.mp ht').1 (abs_le.mp ht').2
  have hP := sq_le_sq' (abs_le.mp hp').1 (abs_le.mp hp').2
  have hY := sq_le_sq' (abs_le.mp hy').1 (abs_le.mp hy').2
  have hbnd : (2 - b.2 - 5 * d ^ 2) ^ 2 + (b.2 + r) ^ 2 + (d + r) ^ 2 ≤ 2 := by
    have hq₀ : 0 ≤ 1 - b.2 := by dsimp [pHigh] at hhi; linarith [sq_nonneg d]
    have hq₁ : 1 - b.2 ≤ d := by dsimp [pLow] at hlo; linarith
    have hq₂ := mul_self_le_mul_self hq₀ hq₁
    have hbr : b.2 + r ≤ 1 := by
      norm_num [pHigh, d] at hhi hr' ⊢
      linarith
    have hδr : d + r ≤ 2 * d := by norm_num [d] at hr' ⊢; linarith
    have hδr' := sq_le_sq' (show -(2 * d) ≤ d + r by norm_num [d]; linarith) hδr
    have hm₀ : 0 ≤ r * (2 - 2 * b.2 - r) := by
      apply mul_nonneg hr
      linarith
    have hbr' : (b.2 + r) ^ 2 ≤ b.2 ^ 2 + 2 * r := by nlinarith only [hm₀]
    norm_num [d] at hq₂ hδr' hq₀ hr' ⊢
    nlinarith only [hq₂, hδr', hq₀, hr', hbr']
  have hnorm : ‖v‖ ^ 2 ≤ 2 := by rw [← TPY_sq hq]; linarith
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  exact (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr hnorm

noncomputable def radiusOf (b : Plane) : ℝ := ‖xyz b.1 b.2 0‖

lemma radiusOf_sq (b : Plane) : radiusOf b ^ 2 = b.1 ^ 2 + b.2 ^ 2 := by
  simp [radiusOf, norm_xyz_sq]

lemma radiusOf_nn (b : Plane) : 0 ≤ radiusOf b := norm_nonneg _

lemma radiusOf_lt {b : Plane} (hb : b ∈ majorDomain) : radiusOf b < 1 := by
  have hh : b.1 ^ 2 + b.2 ^ 2 < (1 : ℝ) ^ 2 := hb.1
  rw [← radiusOf_sq] at hh
  by_contra! h
  nlinarith [mul_self_le_mul_self zero_le_one h]

noncomputable def extent (r : ℝ) (b : Plane) : ℝ :=
  Real.sqrt (2 - (radiusOf b + r) ^ 2)

lemma extent_sq {r : ℝ} {b : Plane} (hr : 0 ≤ r) (hbr : radiusOf b + r ≤ 1) :
    extent r b ^ 2 = 2 - (radiusOf b + r) ^ 2 := by
  have h := mul_self_le_mul_self (add_nonneg (radiusOf_nn b) hr) hbr
  exact Real.sq_sqrt (by nlinarith)

lemma extent_ge_one {r : ℝ} {b : Plane} (hr : 0 ≤ r) (hbr : radiusOf b + r ≤ 1) :
    1 ≤ extent r b := by
  have h := mul_self_le_mul_self (add_nonneg (radiusOf_nn b) hr) hbr
  exact (Real.le_sqrt (by norm_num) (by nlinarith)).mpr (by nlinarith)

-- Shift a vertical cylinder away from whichever single tilted bundle it meets.
noncomputable def majorZ (r : ℝ) (b : Plane) : ℝ := by
  classical
  exact if b ∈ badStrip 1 then -(extent r b - 1)
    else if b ∈ badStrip (-1) then extent r b - 1 else 0

noncomputable def majorCenter (r : ℝ) (b : Plane) : Space := xyz b.1 b.2 (majorZ r b)

lemma major_fit {r : ℝ} (hr : 0 ≤ r) {b : Plane} (hbr : radiusOf b + r ≤ 1) :
    cylinder 2 r (majorCenter r b) ez ⊆ Metric.closedBall 0 (Real.sqrt 2) := by
  have hH := extent_ge_one hr hbr
  have hz : |majorZ r b| ≤ extent r b - 1 := by
    have h := sub_nonneg.mpr hH
    unfold majorZ
    split_ifs
    · rw [abs_neg, abs_of_nonneg h]
    · rw [abs_of_nonneg h]
    · simpa using h
  have haz : |majorZ r b| + 2 / 2 ≤ extent r b := by linarith
  apply cylinder_fit_of_bound (Real.sqrt_nonneg _) ez_unit
  rw [majorCenter, transverse_ez_xyz, axial_ez, xyz_2, Real.sq_sqrt (by norm_num)]
  change (radiusOf b + r) ^ 2 + (|majorZ r b| + 2 / 2) ^ 2 ≤ 2
  have h := mul_self_le_mul_self (show 0 ≤ |majorZ r b| + 2 / 2 by positivity) haz
  nlinarith [extent_sq hr hbr]

lemma minor_side_of_major {q r : ℝ} (hq : Sign q) {b : Plane} (hb : b ∈ majorDomain)
    (hs : b ∈ badStrip q) {v : Space} (hv : v ∈ cylinder 2 r (majorCenter r b) ez) :
    Z q v ≤ 2 - extent r b := by
  have ht := ((cylinder_ez_iff r b.1 b.2 (majorZ r b) v).mp hv).1
  have h := abs_le.mp ht
  rcases hq with (rfl | rfl)
  · rw [majorZ, if_pos hs] at h
    unfold Z
    linarith
  · have hn : b ∉ badStrip 1 := fun hp => major_not_both hb ⟨hp, hs⟩
    rw [majorZ, if_neg hn, if_pos hs] at h
    unfold Z
    linarith

lemma X_Y_near_major {q r : ℝ} (hq : Sign q) (hr : 0 ≤ r) {b : Plane} {v : Space}
    (hv : v ∈ cylinder 2 r (majorCenter r b) ez) :
    |X q v - X q (xyz b.1 b.2 0)| ≤ r ∧ |Y q v - Y q (xyz b.1 b.2 0)| ≤ r := by
  have hn := ((cylinder_ez_iff r b.1 b.2 (majorZ r b) v).mp hv).2
  have h := mul_self_le_mul_self (norm_nonneg _) hn
  rw [← pow_two, ← pow_two, norm_xyz_sq] at h
  have hh := XY_sq hq (v - xyz b.1 b.2 0)
  simp only [X_sub, Y_sub, WithLp.ofLp_sub, Pi.sub_apply, xyz_0, xyz_1] at hh
  exact sq_sum_bounds hr (by linarith)

lemma minor_clear_above {q r : ℝ} (hq : Sign q) (hr : 0 ≤ r) (hr' : r ≤ d ^ 4)
    {b : Plane} (hb : b ∈ minorDomain) {v : Space}
    (hv : v ∈ cylinder 2 r (minorCenter q b) (minorAxis q)) :
    0 < Z q v := by
  obtain ⟨-, hb1, hp0, hp1⟩ := minorDomain_bounds hb
  have hp := (sq_sum_bounds hr (axis_minor_cylinder_sq hq hv).2).1
  have hfit := minor_fit hq hr hr' hb hv
  have hn : ‖v‖ ≤ Real.sqrt 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hfit
  have hn2 := mul_self_le_mul_self (norm_nonneg _) hn
  rw [← pow_two, ← pow_two, Real.sq_sqrt (by norm_num), ← XYZ_sq hq] at hn2
  have hX : X q v ≤ 2 := by
    by_contra! hz
    nlinarith [sq_nonneg (Y q v), sq_nonneg (Z q v),
      mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 2) hz]
  have hprod := mul_le_mul_of_nonneg_left hX (show 0 ≤ tilt by norm_num [tilt, d])
  have hp' := (abs_le.mp hp).1
  have hrel : 0 < tiltCos * Z q v := by
    unfold P at hp'
    norm_num [tilt, d, pLow] at hprod hp0 hr' hp'
    linarith
  exact pos_of_mul_pos_right hrel tiltCos_pos.le

lemma major_minor_disjoint {q r : ℝ} (hq : Sign q) (hr : 0 ≤ r) (hr' : r ≤ d ^ 4)
    {b hb' : Plane} (hb : b ∈ majorDomain) (hbr : radiusOf b + r ≤ 1)
    (hh : hb' ∈ minorDomain) :
    Disjoint (cylinder 2 r (majorCenter r b) ez)
      (cylinder 2 r (minorCenter q hb') (minorAxis q)) := by
  apply Set.disjoint_left.mpr
  intro v hmaj hmin
  let x₀ := X q (xyz b.1 b.2 0)
  let y₀ := Y q (xyz b.1 b.2 0)
  let p := hb'.2
  obtain ⟨hband, hlat, hp0, hp1⟩ := minorDomain_bounds hh
  change pLow < p at hp0
  change p < pHigh at hp1
  obtain ⟨ht, hsum⟩ := axis_minor_cylinder_sq hq hmin
  obtain ⟨hpp, hyy⟩ := sq_sum_bounds hr hsum
  change |P q v - p| ≤ r at hpp
  have hp' := (abs_le.mp hpp).1
  obtain ⟨hx₀, hy₀⟩ := X_Y_near_major hq hr hmaj
  change |X q v - x₀| ≤ r at hx₀
  change |Y q v - y₀| ≤ r at hy₀
  have hx₀' := abs_le.mp hx₀
  have hY : |y₀| ≤ 2 * d := by
    have h₁ := abs_le.mp hy₀
    have h₂ := abs_le.mp hyy
    have h₃ := abs_le.mp hlat
    norm_num [d] at h₃ hr' ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hXY : x₀ ^ 2 + y₀ ^ 2 = radiusOf b ^ 2 := by
    dsimp [x₀, y₀]
    rw [XY_sq hq, radiusOf_sq, xyz_0, xyz_1]
  have hx₀abs := (sq_sum_bounds (radiusOf_nn b) hXY.le).1
  have hXv : X q v ≤ 1 := by
    linarith [(abs_le.mp hx₀abs).2, hx₀'.2]
  have hyprod : |y₀ + mkCos * (d * hinge)| ≤ mkCos * wide := by
    have h₁ := abs_le.mp hy₀
    have h₂ := abs_le.mp hyy
    have h₃ := abs_lt.mp hband
    have hsmall : 2 * r ≤ mkCos * d ^ 3 := by
      have hc := mkCos_lower
      norm_num [d] at hc hr' ⊢
      linarith
    unfold wide
    rw [mul_add]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hstrip : b ∈ badStrip q := by
    change |q * b.2 - d * (b.1 - hinge)| ≤ wide
    have he : y₀ + mkCos * (d * hinge) =
        mkCos * (q * b.2 - d * (b.1 - hinge)) := by
      simp only [y₀, Y, xyz_0, xyz_1]
      ring
    rw [he, abs_mul, abs_of_pos mkCos_pos] at hyprod
    exact le_of_mul_le_mul_left hyprod mkCos_pos
  have hcut : b.1 < cut := by
    by_contra! hc
    apply hb.2
    refine ⟨hc, ?_⟩
    rcases hq with (rfl | rfl)
    · exact Or.inl hstrip
    · exact Or.inr hstrip
  have hs := minor_side_of_major hq hb hstrip hmaj
  have hrho : (radiusOf b + r) ^ 2 ≤ x₀ ^ 2 + y₀ ^ 2 + 3 * r := by
    rw [hXY]
    have hmul : 0 ≤ r * (3 - 2 * radiusOf b - r) := by
      apply mul_nonneg hr
      linarith
    nlinarith only [hmul]
  have hcpos := tiltCos_pos
  have hcle := tiltCos_le
  have htilt : 0 ≤ tilt := by norm_num [tilt, d]
  have hZlo (z₁ : ℝ) (hz₁ : 0 ≤ z₁) (hz₁' : z₁ ≤ P q v - tilt * X q v) :
      z₁ ≤ Z q v := by
    have he : P q v - tilt * X q v = tiltCos * Z q v := by unfold P; ring
    rw [he] at hz₁'
    by_contra! hz
    have hm := mul_lt_mul_of_pos_left hz hcpos
    have hm' := mul_le_of_le_one_left hz₁ hcle
    linarith
  suffices hclear : ∃ z₁ : ℝ, z₁ ≤ Z q v ∧ 0 ≤ 2 - z₁ ∧
      (2 - z₁) ^ 2 + (radiusOf b + r) ^ 2 < 2 by
    obtain ⟨z₁, hz₁, hzpos, hnorm⟩ := hclear
    have hH : extent r b ≤ 2 - z₁ := by linarith
    have hH0 : 0 ≤ extent r b := Real.sqrt_nonneg _
    have hH' := mul_self_le_mul_self hH0 hH
    nlinarith [extent_sq hr hbr]
  by_cases hsign : x₀ ≤ 0
  · refine ⟨p - d ^ 2, ?_, ?_, ?_⟩
    · have hsmallX : X q v ≤ r := by linarith
      have ha := mul_le_mul_of_nonneg_left hsmallX htilt
      have hrtilt := mul_le_mul_of_nonneg_left hr' htilt
      apply hZlo
      · norm_num [pLow, d] at hp0 ⊢
        linarith
      · norm_num [tilt, d] at ha hrtilt hr' ⊢
        linarith
    · norm_num [pHigh, d] at hp1 ⊢
      linarith
    · have hT : -p - 5 * d ^ 2 ≤ T q v := by
        have ht' := (abs_le.mp ht).1
        change -1 ≤ T q v - tCenter p at ht'
        unfold tCenter at ht'
        linarith
      have hTneg : -p - 5 * d ^ 2 ≤ 0 := by norm_num [pLow, d] at hp0 ⊢; linarith
      have hTC : -p - 5 * d ^ 2 ≤ tiltCos * T q v := by
        have ht₁ := mul_le_mul_of_nonpos_right hcle hTneg
        have ht₂ := mul_le_mul_of_nonneg_left hT hcpos.le
        linarith
      have hP' : p - r ≤ P q v := by linarith
      have hPC := mul_le_mul_of_nonneg_left hP' htilt
      have he := X_eq_TP q v
      have hxlo : -p + 13 * d ^ 2 ≤ x₀ := by
        norm_num [tilt, pLow, d] at hPC hTC hp0 hr' he ⊢
        linarith
      have hx₂ := sq_le_sq' (show -(p - 13 * d ^ 2) ≤ x₀ by linarith only [hxlo])
        (show x₀ ≤ p - 13 * d ^ 2 by
        norm_num [pLow, d] at hp0 ⊢; linarith)
      have hy₂ := sq_le_sq' (abs_le.mp hY).1 (abs_le.mp hY).2
      have hδ₀ : 0 ≤ 1 - p := by norm_num [pHigh, d] at hp1; linarith
      have hδ₁ : 1 - p ≤ d := by dsimp [pLow] at hp0; linarith
      have hδ₂ := mul_self_le_mul_self hδ₀ hδ₁
      norm_num [d, pLow] at hx₂ hy₂ hδ₂ hr' hp0 ⊢
      nlinarith only [hx₂, hy₂, hδ₂, hp0, hr', hrho]
  · refine ⟨1 - d - 21 * d ^ 2, ?_, ?_, ?_⟩
    · have ha := mul_le_mul_of_nonneg_left hXv htilt
      apply hZlo _ (by norm_num [d])
      norm_num [tilt, pLow, d] at ha hr' hp0 ⊢
      linarith
    · norm_num [d]
    · have hbc : b.1 ^ 2 + b.2 ^ 2 ≤ (1 : ℝ) ^ 2 := hb.1.le
      have hbx := (abs_le.mp (sq_sum_bounds zero_le_one hbc).1).2
      have hst : |q * b.2 - d * (b.1 - hinge)| ≤ wide := hstrip
      have hye : q * b.2 ≤ 3 * d := by
        have ht := (abs_le.mp hst).2
        norm_num [wide, plumeWidth, hinge, d] at ht ⊢
        linarith only [ht, hbx]
      have hxx : x₀ = mkCos * (b.1 + d * (q * b.2)) := by
        simp only [x₀, X, xyz_0, xyz_1]
        ring
      have harg : 0 ≤ b.1 + d * (q * b.2) := by
        by_contra! h'
        have hh' := mul_neg_of_pos_of_neg mkCos_pos h'
        linarith
      have hxx' : x₀ ≤ b.1 + d * (q * b.2) := by
        rw [hxx]
        exact mul_le_of_le_one_left harg mkCos_le
      have hx' : x₀ ≤ 1 - d - 47 * d ^ 2 := by
        norm_num [cut, d] at hye hcut hxx' ⊢
        linarith
      have hx₂ := sq_le_sq' (show -(1 - d - 47 * d ^ 2) ≤ x₀ by
        have : 0 < x₀ := lt_of_not_ge hsign
        norm_num [d]
        linarith) hx'
      have hy₂ := sq_le_sq' (abs_le.mp hY).1 (abs_le.mp hY).2
      norm_num [d] at hx₂ hy₂ hr' ⊢
      linarith only [hx₂, hy₂, hr', hrho]

end CylinderPacking
end

noncomputable section
namespace CylinderPacking

open Set MeasureTheory
open scoped ENNReal

abbrev area (s : Set Plane) : ℝ := (volume : Measure Plane).real s

lemma disk_open (R : ℝ) : IsOpen (disk R) :=
  isOpen_lt (by fun_prop) continuous_const

lemma closedDisk_closed (R : ℝ) : IsClosed (closedDisk R) :=
  isClosed_le (by fun_prop) continuous_const

lemma disk_subset_closedDisk (R : ℝ) : disk R ⊆ closedDisk R := by
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2
  exact le_of_lt (show p.1 ^ 2 + p.2 ^ 2 < R ^ 2 from hp)

lemma closedDisk_compact : IsCompact (closedDisk 1) := by
  apply (isCompact_Icc (a := ((-1 : ℝ), (-1 : ℝ))) (b := (1, 1))).of_isClosed_subset
    (closedDisk_closed 1)
  intro b hb
  have h := sq_sum_bounds zero_le_one hb
  exact ⟨⟨(abs_le.mp h.1).1, (abs_le.mp h.2).1⟩,
    ⟨(abs_le.mp h.1).2, (abs_le.mp h.2).2⟩⟩

lemma strip_closed (q : ℝ) : IsClosed (badStrip q) :=
  isClosed_le (by fun_prop) continuous_const

lemma blocked_closed : IsClosed blocked :=
  (isClosed_le continuous_const continuous_fst).inter ((strip_closed 1).union (strip_closed (-1)))

lemma major_open : IsOpen majorDomain := (disk_open 1).sdiff blocked_closed

lemma minor_open : IsOpen minorDomain := isOpen_Ioo.prod isOpen_Ioo

lemma rect_area (a b c e : ℝ) (h₁ : a ≤ b) (h₂ : c ≤ e) :
    area (Icc a b ×ˢ Icc c e) = (b - a) * (e - c) := by
  rw [area, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr h₁),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h₂)]

lemma minor_compact_superset : ∃ s : Set Plane, IsCompact s ∧ minorDomain ⊆ s := by
  refine ⟨Icc (mkCos * (-d * hinge - plumeWidth)) (mkCos * (-d * hinge + plumeWidth)) ×ˢ
    Icc pLow pHigh, isCompact_Icc.prod isCompact_Icc, ?_⟩
  exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

lemma minor_finite_volume : volume minorDomain ≠ ∞ := by
  obtain ⟨s, hs, hsub⟩ := minor_compact_superset
  exact measure_ne_top_of_subset hsub hs.measure_lt_top.ne

lemma minor_area :
    area minorDomain = mkCos * d ^ 2 * (d - 5 * d ^ 2) := by
  have hb : 0 ≤ (mkCos * (-d * hinge + plumeWidth)) - mkCos * (-d * hinge - plumeWidth) := by
    have h : 0 ≤ mkCos * (2 * plumeWidth) :=
      mul_nonneg mkCos_pos.le (by norm_num [plumeWidth, d])
    linarith
  have hp : 0 ≤ pHigh - pLow := by norm_num [pHigh, pLow, d]
  rw [minorDomain, area, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hp]
  unfold plumeWidth pHigh pLow
  ring

lemma closedDisk_area_eq : area (closedDisk 1) = area (disk 1) := by
  let B : Set Plane := {b | b.1 ^ 2 + b.2 ^ 2 = (1 : ℝ)}
  have hBm : MeasurableSet B :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hB : volume B = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hBm]
    have hz (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' B) = 0 := by
      let y₀ := Real.sqrt (1 - x ^ 2)
      have hsub : Prod.mk x ⁻¹' B ⊆ {y₀} ∪ {-y₀} := by
        intro y hy
        have he : x ^ 2 + y ^ 2 = 1 := hy
        have hh0 : 0 ≤ 1 - x ^ 2 := by linarith [sq_nonneg y]
        have hh : y ^ 2 = y₀ ^ 2 := by
          change _ = (Real.sqrt (1 - x ^ 2)) ^ 2
          rw [Real.sq_sqrt hh0]
          linarith
        simpa only [mem_union, mem_singleton_iff] using sq_eq_sq_iff_eq_or_eq_neg.mp hh
      apply measure_mono_null hsub
      exact measure_union_null (by simp) (by simp)
    simp_rw [hz, lintegral_zero]
  have he : closedDisk 1 \ B = disk 1 := by
    ext v
    change (v.1 ^ 2 + v.2 ^ 2 ≤ 1 ^ 2 ∧ ¬v.1 ^ 2 + v.2 ^ 2 = 1) ↔ v.1 ^ 2 + v.2 ^ 2 < 1 ^ 2
    norm_num
    exact lt_iff_le_and_ne.symm
  rw [← he]
  exact (measureReal_sdiff_null (μ := (volume : Measure Plane))
    (s₁ := closedDisk 1) (s₂ := B) (by simp [measureReal_def, hB])
    (by simp [hB])).symm

def trimmed (q : ℝ) : Set Plane := {b | b.1 ∈ Icc cut 1 ∧ b ∈ badStrip q}

lemma trimmed_closed (q : ℝ) : IsClosed (trimmed q) :=
  (isClosed_Icc.preimage continuous_fst).inter (strip_closed q)

lemma trimmed_volume {q : ℝ} (hq : Sign q) :
    volume (trimmed q) = ENNReal.ofReal (1 - cut) * ENNReal.ofReal (2 * wide) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (trimmed_closed q).measurableSet]
  have he (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' trimmed q) =
      (Icc cut 1).indicator (fun _ => ENNReal.ofReal (2 * wide)) x := by
    by_cases hx : x ∈ Icc cut 1
    · rw [indicator_of_mem hx]
      let k := q * d * (x - hinge)
      have hpre : Prod.mk x ⁻¹' trimmed q = Icc (k - wide) (k + wide) := by
        ext y
        change (x ∈ Icc cut 1 ∧ |q * y - d * (x - hinge)| ≤ wide) ↔
          k - wide ≤ y ∧ y ≤ k + wide
        rw [abs_le]
        simp only [hx, true_and]
        dsimp [k]
        rcases hq with (rfl | rfl)
        · constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
        · constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
      rw [hpre, Real.volume_Icc]
      congr 1
      ring
    · rw [indicator_of_notMem hx]
      have hz : Prod.mk x ⁻¹' trimmed q = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ hy => hx hy.1
      simp [hz]
  simp_rw [he]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, mul_comm]

lemma trimmed_area {q : ℝ} (hq : Sign q) :
    area (trimmed q) = (1 - cut) * (2 * wide) := by
  rw [area, measureReal_def, trimmed_volume hq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num [cut, d]), ENNReal.toReal_ofReal (by norm_num [wide, plumeWidth, d])]

lemma trimmed_finite {q : ℝ} (hq : Sign q) : volume (trimmed q) ≠ ∞ := by
  rw [trimmed_volume hq]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

def overlapBox : Set Plane :=
  Icc (1 - 3 * d / 4) (1 - d / 4) ×ˢ Icc (-(d ^ 2 / 4)) (d ^ 2 / 4)

lemma overlap_area : area overlapBox = d ^ 3 / 4 := by
  rw [overlapBox, rect_area _ _ _ _ (by norm_num [d]) (by norm_num [d])]
  ring

lemma overlap_subset : overlapBox ⊆ trimmed 1 ∩ trimmed (-1) := by
  intro p hp
  obtain ⟨⟨hx₁, hx₂⟩, hy₁, hy₂⟩ := hp
  have ht : p.1 ∈ Icc cut 1 := by
    constructor <;> (norm_num [cut, d] at hx₁ hx₂ ⊢; linarith)
  refine ⟨⟨ht, ?_⟩, ht, ?_⟩
  all_goals
    unfold badStrip
    rw [Set.mem_ofPred, abs_le]
    norm_num [hinge, wide, plumeWidth, d] at hx₁ hx₂ hy₁ hy₂ ⊢
    exact ⟨by linarith, by linarith⟩

/-- The shared rectangle in the two removed strips makes the net area gain positive. -/
lemma area_gap : area (closedDisk 1) < area majorDomain + 2 * area minorDomain := by
  have hp : Sign 1 := Or.inl rfl
  have hm : Sign (-1) := Or.inr rfl
  have hDisk : volume (disk 1) ≠ ∞ :=
    measure_ne_top_of_subset (disk_subset_closedDisk 1) closedDisk_compact.measure_lt_top.ne
  have hab := measureReal_sdiff_add_inter (μ := (volume : Measure Plane))
    (s := disk 1) blocked_closed.measurableSet hDisk
  have hsub : disk 1 ∩ blocked ⊆ trimmed 1 ∪ trimmed (-1) := by
    intro b ⟨h₁, hc, hs⟩
    have hi : b.1 ∈ Icc cut 1 :=
      ⟨hc, (abs_le.mp (sq_sum_bounds zero_le_one (le_of_lt h₁)).1).2⟩
    exact hs.elim (fun h => Or.inl ⟨hi, h⟩) (fun h => Or.inr ⟨hi, h⟩)
  have hUnion : volume (trimmed 1 ∪ trimmed (-1)) ≠ ∞ :=
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(trimmed_finite hp).lt_top, (trimmed_finite hm).lt_top⟩)).ne
  have hrem : area (disk 1 ∩ blocked) ≤ area (trimmed 1 ∪ trimmed (-1)) :=
    measureReal_mono hsub hUnion
  have hInt : volume (trimmed 1 ∩ trimmed (-1)) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left (trimmed_finite hp)
  have hover : area overlapBox ≤ area (trimmed 1 ∩ trimmed (-1)) :=
    measureReal_mono overlap_subset hInt
  have hSum : area (trimmed 1 ∪ trimmed (-1)) + area (trimmed 1 ∩ trimmed (-1)) =
      area (trimmed 1) + area (trimmed (-1)) :=
    measureReal_union_add_inter (μ := (volume : Measure Plane))
    (s := trimmed 1) (trimmed_closed (-1)).measurableSet (trimmed_finite hp) (trimmed_finite hm)
  rw [overlap_area] at hover
  rw [trimmed_area hp, trimmed_area hm] at hSum
  rw [closedDisk_area_eq, minor_area]
  change area majorDomain + area (disk 1 ∩ blocked) = area (disk 1) at hab
  have hCos := mkCos_lower
  norm_num [cut, wide, plumeWidth, d] at hover hSum hCos ⊢
  linarith

end CylinderPacking
end

noncomputable section
namespace CylinderPacking

open Set MeasureTheory
open scoped ENNReal

abbrev Cell := ℤ × ℤ

def lo (s : ℝ) (i : ℤ) : ℝ := (i : ℝ) * s

def halfInterval (s : ℝ) (i : ℤ) : Set ℝ := Ico (lo s i) (lo s i + s)

def fullInterval (s : ℝ) (i : ℤ) : Set ℝ := Icc (lo s i) (lo s i + s)

def halfCell (s : ℝ) (k : Cell) : Set Plane :=
  halfInterval s k.1 ×ˢ halfInterval s k.2

def fullCell (s : ℝ) (k : Cell) : Set Plane :=
  fullInterval s k.1 ×ˢ fullInterval s k.2

def cells (s : ℝ) (F : Finset Cell) : Set Plane :=
  ⋃ k ∈ F, halfCell s k

lemma lo_add_one (s : ℝ) (i : ℤ) : lo s i + s = lo s (i + 1) := by
  unfold lo
  push_cast
  ring

lemma lo_le {s : ℝ} (hs : 0 ≤ s) {i j : ℤ} (h : i ≤ j) : lo s i ≤ lo s j :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) hs

lemma floor_mem_halfInterval {s : ℝ} (hs : 0 < s) (x : ℝ) :
    x ∈ halfInterval s ⌊x / s⌋ := by
  refine ⟨(le_div_iff₀ hs).mp (Int.floor_le (x / s)), ?_⟩
  change x < lo s ⌊x / s⌋ + s
  rw [lo_add_one, lo]
  push_cast
  exact (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x / s))

lemma halfCell_disjoint {s : ℝ} (hs : 0 ≤ s) : Pairwise (fun k j => Disjoint (halfCell s k) (halfCell s j)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro p ha hb
  have key {i j : ℤ} {x : ℝ} (hxi : x ∈ halfInterval s i)
      (hxj : x ∈ halfInterval s j) (hij : i < j) : False := by
    have h := lo_le hs (Int.add_one_le_iff.mpr hij)
    rw [← lo_add_one] at h
    exact (not_lt_of_ge (h.trans hxj.1)) hxi.2
  rcases lt_trichotomy a.1 b.1 with (h | h | h)
  · exact key ha.1 hb.1 h
  · rcases lt_trichotomy a.2 b.2 with (h' | h' | h')
    · exact key ha.2 hb.2 h'
    · exact hab (Prod.ext h h')
    · exact key hb.2 ha.2 h'
  · exact key hb.1 ha.1 h

lemma halfCell_sub_full (s : ℝ) (k : Cell) : halfCell s k ⊆ fullCell s k :=
  prod_mono Ico_subset_Icc_self Ico_subset_Icc_self

lemma fullCell_compact (s : ℝ) (k : Cell) : IsCompact (fullCell s k) :=
  isCompact_Icc.prod isCompact_Icc

lemma halfCell_finite (s : ℝ) (k : Cell) : volume (halfCell s k) ≠ ∞ :=
  measure_ne_top_of_subset (halfCell_sub_full s k) (fullCell_compact s k).measure_lt_top.ne

lemma cell_area {s : ℝ} (hs : 0 ≤ s) (k : Cell) : area (halfCell s k) = s ^ 2 := by
  rw [halfCell, halfInterval, halfInterval, area, measureReal_def, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs, pow_two]

lemma cells_area {s : ℝ} (hs : 0 ≤ s) (F : Finset Cell) :
    area (cells s F) = (F.card : ℝ) * s ^ 2 := by
  rw [area, cells, measureReal_biUnion_finset
    (fun _ _ _ _ hij => halfCell_disjoint hs hij)
    (fun _ _ => measurableSet_Ico.prod measurableSet_Ico)
    (fun k _ => halfCell_finite s k)]
  change (∑ k ∈ F, area (halfCell s k)) = _
  simp [cell_area hs]

lemma cells_finite (s : ℝ) (F : Finset Cell) : volume (cells s F) ≠ ∞ := by
  classical
  exact ((measure_biUnion_finset_le F (halfCell s)).trans_lt
    ((ENNReal.sum_ne_top.mpr (fun k _ => halfCell_finite s k)).lt_top)).ne

lemma cell_dist {s : ℝ} {k : Cell} {p q : Plane}
    (hp : p ∈ fullCell s k) (hq : q ∈ fullCell s k) : dist p q ≤ s := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨abs_le.mpr ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩,
    abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩⟩

lemma grid_cover {K U : Set Plane} {δ s : ℝ} (hK : IsCompact K)
    (hSub : Metric.thickening δ K ⊆ U) (hs : 0 < s) (hsδ : s < δ) :
    ∃ F : Finset Cell, K ⊆ cells s F ∧ ∀ k ∈ F, fullCell s k ⊆ U := by
  classical
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨N, hN⟩ := exists_int_gt (R / s + 2)
  let F := ((Finset.Icc (-N) N).product (Finset.Icc (-N) N)).filter
    (fun k => ∃ p ∈ K, p ∈ halfCell s k)
  refine ⟨F, ?_, ?_⟩
  · intro p hp
    let k : Cell := (⌊p.1 / s⌋, ⌊p.2 / s⌋)
    have hk₁ := floor_mem_halfInterval hs p.1
    have hk₂ := floor_mem_halfInterval hs p.2
    have hpr := hR hp
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hpr
    have hp₁ : |p.1| ≤ R := by simpa using hpr.1
    have hp₂ : |p.2| ≤ R := by simpa using hpr.2
    have bound (x : ℝ) (hx : |x| ≤ R) : ⌊x / s⌋ ∈ Finset.Icc (-N) N := by
      rw [Finset.mem_Icc]
      have ha := (div_le_div_iff_of_pos_right hs).mpr (abs_le.mp hx).2
      have hb := (div_le_div_iff_of_pos_right hs).mpr (abs_le.mp hx).1
      rw [neg_div] at hb
      have hn₁ : -(N : ℝ) ≤ (⌊x / s⌋ : ℝ) := by
        linarith [Int.lt_floor_add_one (x / s)]
      have hn₂ : (⌊x / s⌋ : ℝ) ≤ (N : ℝ) := by
        linarith [Int.floor_le (x / s)]
      exact ⟨by exact_mod_cast hn₁, by exact_mod_cast hn₂⟩
    have hk : k ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨bound _ hp₁, bound _ hp₂⟩, p, hp, hk₁, hk₂⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, hk₁, hk₂⟩⟩
  · intro k hk p hp
    obtain ⟨q, hq, hqcell⟩ := (Finset.mem_filter.mp hk).2
    exact hSub (Metric.mem_thickening_iff.mpr ⟨q, hq,
      (cell_dist hp (halfCell_sub_full s k hqcell)).trans_lt hsδ⟩)

lemma compact_outer_real {K : Set Plane} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set Plane, K ⊆ U ∧ IsOpen U ∧ volume U ≠ ∞ ∧ area U < area K + ε := by
  have hfin := hK.measure_lt_top (μ := (volume : Measure Plane))
  have hpos : 0 < area K + ε := by linarith [measureReal_nonneg (μ := volume) (s := K)]
  have hh : volume K < ENNReal.ofReal (area K + ε) := by
    rw [← ofReal_measureReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
  obtain ⟨U, hSub, hU, hlt⟩ := hK.exists_isOpen_lt_of_lt _ hh
  have hUfin : volume U ≠ ∞ := (hlt.trans ENNReal.ofReal_lt_top).ne
  refine ⟨U, hSub, hU, hUfin, ?_⟩
  have he := (ENNReal.toReal_lt_toReal hUfin ENNReal.ofReal_ne_top).mpr hlt
  rw [ENNReal.toReal_ofReal hpos.le] at he
  exact he

lemma compact_inner_real {U : Set Plane} (hU : IsOpen U) (hfin : volume U ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set Plane, K ⊆ U ∧ IsCompact K ∧ area U - ε < area K := by
  by_cases h : 0 ≤ area U - ε
  · have hpos : 0 < area U := by linarith
    have hh : ENNReal.ofReal (area U - ε) < volume U := by
      rw [← ofReal_measureReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
    obtain ⟨K, hSub, hK, hlt⟩ := hU.exists_lt_isCompact hh
    have he := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hK.measure_lt_top.ne).mpr hlt
    rw [ENNReal.toReal_ofReal h] at he
    exact ⟨K, hSub, hK, he⟩
  · exact ⟨∅, empty_subset _, isCompact_empty, (lt_of_not_ge h).trans_le measureReal_nonneg⟩

/-- Cover the old disk from outside and the new domains from inside.
The inner cells are both more numerous and slightly larger. -/
lemma grids_of_area_gap :
    ∃ (s b : ℝ) (F A B : Finset Cell), 0 < s ∧ s < b ∧
      closedDisk 1 ⊆ cells s F ∧ (∀ k ∈ A, fullCell b k ⊆ majorDomain) ∧
      (∀ k ∈ B, fullCell b k ⊆ minorDomain) ∧ F.card < A.card + 2 * B.card := by
  let ε := (area majorDomain + 2 * area minorDomain - area (closedDisk 1)) / 8
  have hε : 0 < ε := by dsimp [ε]; linarith [area_gap]
  have hMajorFin : volume majorDomain ≠ ∞ :=
    measure_ne_top_of_subset (s := closedDisk 1) (t := majorDomain)
      (fun _ hx => disk_subset_closedDisk 1 hx.1) closedDisk_compact.measure_lt_top.ne
  obtain ⟨U, hDU, hU, hUfin, hUarea⟩ := compact_outer_real closedDisk_compact hε
  obtain ⟨KA, hKAs, hKA, hKAa⟩ := compact_inner_real major_open hMajorFin hε
  obtain ⟨KB, hKBs, hKB, hKBa⟩ := compact_inner_real minor_open minor_finite_volume hε
  have hGap : area U < area KA + 2 * area KB := by dsimp [ε] at *; linarith
  let J : Set ℝ := {m | m ^ 2 * area U < area KA + 2 * area KB}
  have hJ : IsOpen J := isOpen_lt (by fun_prop) continuous_const
  have h1 : (1 : ℝ) ∈ J := by simpa [J] using hGap
  obtain ⟨η, hη, hηJ⟩ := Metric.isOpen_iff.mp hJ 1 h1
  let m := 1 + η / 2
  have hm : 1 < m := by dsimp [m]; linarith
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have hmJ : m ^ 2 * area U < area KA + 2 * area KB := by
    apply hηJ
    rw [Metric.mem_ball, Real.dist_eq]
    have hh : m - 1 = η / 2 := by dsimp [m]; ring
    rw [hh, abs_of_pos (by positivity)]
    linarith
  obtain ⟨δF, hδF, hTF⟩ := closedDisk_compact.exists_thickening_subset_open hU hDU
  obtain ⟨δA, hδA, hTA⟩ := hKA.exists_thickening_subset_open major_open hKAs
  obtain ⟨δB, hδB, hTB⟩ := hKB.exists_thickening_subset_open minor_open hKBs
  let s := min δF (min δA δB / m) / 2
  let b := s * m
  have hs : 0 < s := by positivity
  have hsb : s < b := by
    dsimp [b]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hm hs
  have hsF : s < δF :=
    (half_lt_self (lt_min hδF (div_pos (lt_min hδA hδB) hm_pos))).trans_le (min_le_left _ _)
  have hbAB : b < min δA δB := by
    apply (lt_div_iff₀ hm_pos).mp
    exact (half_lt_self (lt_min hδF (div_pos (lt_min hδA hδB) hm_pos))).trans_le (min_le_right _ _)
  obtain ⟨F, hFcover, hFU⟩ := grid_cover closedDisk_compact hTF hs hsF
  obtain ⟨A, hAcover, hAsub⟩ := grid_cover hKA hTA (hs.trans hsb)
    (hbAB.trans_le (min_le_left _ _))
  obtain ⟨B, hBcover, hBsub⟩ := grid_cover hKB hTB (hs.trans hsb)
    (hbAB.trans_le (min_le_right _ _))
  refine ⟨s, b, F, A, B, hs, hsb, hFcover, hAsub, hBsub, ?_⟩
  have hFsub : cells s F ⊆ U := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ : ∃ k ∈ F, x ∈ halfCell s k := by simpa [cells] using hx
    exact hFU k hk (halfCell_sub_full s k hxk)
  have hFa : area (cells s F) ≤ area U := measureReal_mono hFsub hUfin
  have hAa : area KA ≤ area (cells b A) := measureReal_mono hAcover (cells_finite b A)
  have hBa : area KB ≤ area (cells b B) := measureReal_mono hBcover (cells_finite b B)
  rw [cells_area hs.le] at hFa
  rw [cells_area (hs.trans hsb).le] at hAa hBa
  have hCalc : (F.card : ℝ) * b ^ 2 ≤ area U * m ^ 2 := by
    change (F.card : ℝ) * (s * m) ^ 2 ≤ _
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hFa (sq_nonneg m)
  have hf : (F.card : ℝ) * b ^ 2 < ((A.card : ℝ) + 2 * (B.card : ℝ)) * b ^ 2 := by
    nlinarith only [hCalc, hmJ, hAa, hBa]
  have hb : 0 < b ^ 2 := sq_pos_of_pos (hs.trans hsb)
  exact_mod_cast (lt_of_mul_lt_mul_right hf hb.le)

end CylinderPacking
end

noncomputable section
namespace CylinderPacking

open OMA.S_mo_382533
open Set

def PackIn {ι : Type*} (R l r : ℝ) (center axis : ι → Space) : Prop :=
  (∀ i, ‖axis i‖ = 1) ∧
  (∀ i, cylinder l r (center i) (axis i) ⊆ Metric.closedBall 0 R) ∧
  (∀ i j, i ≠ j →
    Disjoint (interior (cylinder l r (center i) (axis i)))
             (interior (cylinder l r (center j) (axis j))))

lemma pack_reindex {ι κ : Type*} {R l r : ℝ} {center axis : ι → Space}
    (h : PackIn R l r center axis) (e : κ ↪ ι) :
    PackIn R l r (fun i => center (e i)) (fun i => axis (e i)) :=
  ⟨fun i => h.1 (e i), fun i => h.2.1 (e i),
    fun i j hij => h.2.2 (e i) (e j) (fun he => hij (e.injective he))⟩

abbrev dilation (k : ℝ) (hk : k ≠ 0) : Space ≃ₜ Space :=
  Homeomorph.smulOfNeZero k hk

lemma dilate_preimage_cylinder {k : ℝ} (hk : 0 < k) (l r : ℝ) (c u : Space) :
    (dilation k hk.ne') ⁻¹' cylinder (k * l) (k * r) (k • c) u = cylinder l r c u := by
  ext x
  change (|axial u (k • x - k • c)| ≤ k * l / 2 ∧
    ‖transverse u (k • x - k • c)‖ ≤ k * r) ↔
    (|axial u (x - c)| ≤ l / 2 ∧ ‖transverse u (x - c)‖ ≤ r)
  have h : k * l / 2 = k * (l / 2) := by ring
  rw [← smul_sub, axial_smul, abs_mul, abs_of_pos hk, transverse_smul, norm_smul,
    Real.norm_of_nonneg hk.le, h]
  simp only [mul_le_mul_iff_right₀ hk]

lemma scale_pack {ι : Type*} {R l r k : ℝ} {center axis : ι → Space} (hk : 0 < k)
    (h : PackIn R l r center axis) :
    PackIn (k * R) (k * l) (k * r) (fun i => k • center i) axis := by
  refine ⟨h.1, ?_, ?_⟩
  · intro i y hy
    obtain ⟨x, rfl⟩ := (dilation k hk.ne').surjective y
    change x ∈ (dilation k hk.ne') ⁻¹' cylinder (k * l) (k * r) (k • center i) (axis i) at hy
    rw [dilate_preimage_cylinder hk] at hy
    have hx : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using h.2.1 i hy
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖k • x‖ ≤ k * R
    rw [norm_smul, Real.norm_of_nonneg hk.le]
    exact mul_le_mul_of_nonneg_left hx hk.le
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    obtain ⟨x, rfl⟩ := (dilation k hk.ne').surjective y
    change x ∈ (dilation k hk.ne') ⁻¹' interior _ at hyi hyj
    rw [Homeomorph.preimage_interior, dilate_preimage_cylinder hk] at hyi hyj
    exact Set.disjoint_left.mp (h.2.2 i j hij) hyi hyj

lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  have hh : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_contra! h
  nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) h]

lemma parallel_to_disk {ι : Type*} {r : ℝ} (hr : 0 ≤ r) {u : Space} (hu : ‖u‖ = 1)
    {center : ι → Space} (heq : ∀ i, axial u (center i) = 0)
    (hPack : PackIn (Real.sqrt 2) 2 r center (fun _ => u)) :
    ∃ P' : ι → Plane, (∀ i, P' i ∈ closedDisk 1) ∧
      ∀ i j, i ≠ j → (2 * r) ^ 2 ≤ sepSq (P' i) (P' j) := by
  let b := complementBasis hu
  let w (i : ι) : ↥(ℝ ∙ u)ᗮ :=
    ⟨center i, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (heq i)⟩
  let v (i : ι) := b.repr (w i)
  let p (i : ι) : Plane := ((v i).ofLp 0, (v i).ofLp 1)
  have hnorm (e : EuclideanSpace ℝ (Fin 2)) :
      ‖e‖ ^ 2 = e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  refine ⟨p, ?_, ?_⟩
  · intro i
    change (v i).ofLp 0 ^ 2 + (v i).ofLp 1 ^ 2 ≤ 1 ^ 2
    rw [← hnorm, b.repr.norm_map]
    change ‖center i‖ ^ 2 ≤ 1 ^ 2
    have hx : center i + (0 + (1 : ℝ) • u) ∈ cylinder 2 r (center i) u :=
      mem_of_offsets hu (by simp [axial]) (by norm_num) (by simpa using hr)
    have hv : ‖center i + u‖ ≤ Real.sqrt 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hPack.2.1 i hx
    have hp := mul_self_le_mul_self (norm_nonneg _) hv
    rw [← pow_two, ← pow_two, Real.sq_sqrt (by norm_num)] at hp
    have h := orthogonal_norm_sq hu (heq i) 1
    norm_num at h
    nlinarith only [h, hp]
  · intro i j hij
    have hs := pair_separated sqrt_two_lt_two (by norm_num) hr hu
      (hPack.2.1 i) (hPack.2.1 j) (hPack.2.2 i j hij)
    simp only [transverse, heq, zero_smul, sub_zero] at hs
    have hsep := mul_self_le_mul_self (by positivity : 0 ≤ 2 * r) hs
    have he : sepSq (p i) (p j) = ‖center i - center j‖ ^ 2 := by
      calc
        _ = ‖v i - v j‖ ^ 2 := by
          rw [hnorm]
          rfl
        _ = ‖center i - center j‖ ^ 2 := by
          change ‖b.repr (w i) - b.repr (w j)‖ ^ 2 = _
          rw [← map_sub, b.repr.norm_map]
          rfl
    rw [he]
    nlinarith only [hsep]

lemma sep_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hh
  nlinarith only [mul_self_lt_mul_self hb hh, h]

lemma major_same {r : ℝ} (hr : 0 < r) {p q : Plane}
    (hs : (2 * r) ^ 2 ≤ sepSq p q) :
    Disjoint (interior (cylinder 2 r (majorCenter r p) ez))
             (interior (cylinder 2 r (majorCenter r q) ez)) := by
  apply disjoint_of_pair_separated hr ez_unit
  apply sep_of_sq (norm_nonneg _)
  simpa [majorCenter, sepSq, norm_xyz_sq] using hs

lemma minor_same {r s : ℝ} (hr : 0 < r) (hq : Sign s) {p q : Plane}
    (hs : (2 * r) ^ 2 ≤ sepSq p q) :
    Disjoint (interior (cylinder 2 r (minorCenter s p) (minorAxis s)))
             (interior (cylinder 2 r (minorCenter s q) (minorAxis s))) := by
  apply disjoint_of_pair_separated hr (minorAxis_unit hq)
  apply sep_of_sq (norm_nonneg _)
  rw [← transverse_sub, minor_transverse_sq hq, P_sub, Y_sub,
    (minorCenter_coord hq p).2.1, (minorCenter_coord hq p).2.2,
    (minorCenter_coord hq q).2.1, (minorCenter_coord hq q).2.2, add_comm]
  exact hs

lemma minor_opposite {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ d ^ 4)
    {p q : Plane} (hp : p ∈ minorDomain) (hq : q ∈ minorDomain) :
    Disjoint (cylinder 2 r (minorCenter 1 p) (minorAxis 1))
             (cylinder 2 r (minorCenter (-1) q) (minorAxis (-1))) := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  have hp' := minor_clear_above (Or.inl rfl : Sign 1) hr hr' hp hv
  have hq' := minor_clear_above (Or.inr rfl : Sign (-1)) hr hr' hq hw
  unfold Z at hp' hq'
  linarith

lemma assemble {ι κ : Type*} {r : ℝ} (hr : 0 < r) (hr' : r ≤ d ^ 4)
    (a : ι → Plane) (b : κ → Plane)
    (ha : ∀ i, a i ∈ majorDomain) (ha' : ∀ i, radiusOf (a i) + r ≤ 1)
    (hb : ∀ i, b i ∈ minorDomain)
    (hsa : ∀ i j, i ≠ j → (2 * r) ^ 2 ≤ sepSq (a i) (a j))
    (hsb : ∀ i j, i ≠ j → (2 * r) ^ 2 ≤ sepSq (b i) (b j)) :
    PackIn (Real.sqrt 2) 2 r
      (Sum.elim (fun i => majorCenter r (a i))
        (Sum.elim (fun i => minorCenter 1 (b i)) (fun i => minorCenter (-1) (b i))))
      (Sum.elim (fun _ : ι => ez)
        (Sum.elim (fun _ : κ => minorAxis 1) (fun _ : κ => minorAxis (-1)))) := by
  have hp : Sign 1 := Or.inl rfl
  have hm : Sign (-1) := Or.inr rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i | i)
    · exact ez_unit
    · exact minorAxis_unit hp
    · exact minorAxis_unit hm
  · rintro (i | i | i)
    · exact major_fit hr.le (ha' i)
    · exact minor_fit hp hr.le hr' (hb i)
    · exact minor_fit hm hr.le hr' (hb i)
  · rintro (i | i | i) (j | j | j) hij
    · exact major_same hr (hsa i j (fun h => hij (congrArg Sum.inl h)))
    · exact (major_minor_disjoint hp hr.le hr' (ha i) (ha' i) (hb j)).mono
        interior_subset interior_subset
    · exact (major_minor_disjoint hm hr.le hr' (ha i) (ha' i) (hb j)).mono
        interior_subset interior_subset
    · exact (major_minor_disjoint hp hr.le hr' (ha j) (ha' j) (hb i)).symm.mono
        interior_subset interior_subset
    · exact minor_same hr hp (hsb i j (fun h => hij (congrArg (Sum.inr ∘ Sum.inl) h)))
    · exact (minor_opposite hr.le hr' (hb i) (hb j)).mono interior_subset interior_subset
    · exact (major_minor_disjoint hm hr.le hr' (ha j) (ha' j) (hb i)).symm.mono
        interior_subset interior_subset
    · exact (minor_opposite hr.le hr' (hb j) (hb i)).symm.mono interior_subset interior_subset
    · exact minor_same hr hm (hsb i j (fun h => hij (congrArg (Sum.inr ∘ Sum.inr) h)))

end CylinderPacking
end

noncomputable section
namespace CylinderPacking

open Set

def Separated {ι : Type*} (r : ℝ) (p : ι → Plane) : Prop :=
  ∀ i j, i ≠ j → (2 * r) ^ 2 ≤ sepSq (p i) (p j)

def SquareCount (s r : ℝ) (n : ℕ) : Prop :=
  ∃ p : Fin n → Plane, (∀ i, p i ∈ fullCell s (0, 0)) ∧ Separated r p

lemma originCell {s : ℝ} {p : Plane} :
    p ∈ fullCell s (0, 0) ↔ p.1 ∈ Icc 0 s ∧ p.2 ∈ Icc 0 s := by
  change (p.1 ∈ Icc (lo s 0) (lo s 0 + s) ∧ p.2 ∈ Icc (lo s 0) (lo s 0 + s)) ↔ _
  simp [lo]

def offset (s : ℝ) (k : Cell) : Plane := (lo s k.1, lo s k.2)

lemma offset_mem {s b : ℝ} (hsb : s ≤ b) (k : Cell) {p : Plane}
    (hp : p ∈ fullCell s (0, 0)) : offset b k + p ∈ fullCell b k := by
  rcases originCell.mp hp with ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
  change (lo b k.1 ≤ lo b k.1 + p.1 ∧ lo b k.1 + p.1 ≤ lo b k.1 + b) ∧
    (lo b k.2 ≤ lo b k.2 + p.2 ∧ lo b k.2 + p.2 ≤ lo b k.2 + b)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma subtract_offset_mem {s : ℝ} {k : Cell} {p : Plane} (hp : p ∈ fullCell s k) :
    p - offset s k ∈ fullCell s (0, 0) := by
  apply originCell.mpr
  change (0 ≤ p.1 - lo s k.1 ∧ p.1 - lo s k.1 ≤ s) ∧
    (0 ≤ p.2 - lo s k.2 ∧ p.2 - lo s k.2 ≤ s)
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

lemma sepSq_add_left (a p q : Plane) : sepSq (a + p) (a + q) = sepSq p q := by
  simp only [sepSq, Prod.fst_add, Prod.snd_add]
  ring

lemma sepSq_sub_right (a p q : Plane) : sepSq (p - a) (q - a) = sepSq p q := by
  simp only [sepSq, Prod.fst_sub, Prod.snd_sub]
  ring

lemma assign_cells {ι : Type*} {s : ℝ} {F : Finset Cell} (p : ι → Plane)
    (hcover : ∀ i, p i ∈ cells s F) :
    ∃ f : ι → ↥F, ∀ i, p i ∈ halfCell s (f i).val := by
  have h (i : ι) : ∃ k : ↥F, p i ∈ halfCell s k.val := by
    obtain ⟨k, hk, hi⟩ : ∃ k ∈ F, p i ∈ halfCell s k := by
      simpa [cells] using hcover i
    exact ⟨⟨k, hk⟩, hi⟩
  exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩

lemma sepSq_le_of_dist {p q : Plane} {r : ℝ} (h : dist p q ≤ r) :
    sepSq p q ≤ 2 * r ^ 2 := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h
  have hx := mul_self_le_mul_self (abs_nonneg _) h.1
  have hy := mul_self_le_mul_self (abs_nonneg _) h.2
  simp only [← pow_two, sq_abs] at hx hy
  unfold sepSq
  linarith

lemma max_square_count {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    ∃ m : ℕ, 0 < m ∧ SquareCount s r m ∧ ∀ n, SquareCount s r n → n ≤ m := by
  classical
  obtain ⟨F, hF, _⟩ := grid_cover (fullCell_compact s (0, 0))
    (subset_univ (Metric.thickening (2 * r) (fullCell s (0, 0)))) hr (by linarith)
  have upper (n : ℕ) (h : SquareCount s r n) : n ≤ F.card := by
    obtain ⟨p, hp, hSep⟩ := h
    obtain ⟨f, hf⟩ := assign_cells p (fun i => hF (hp i))
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra! hne
      have hi := halfCell_sub_full r (f i).val (hf i)
      have hj := halfCell_sub_full r (f j).val (hf j)
      rw [← hij] at hj
      have hup := sepSq_le_of_dist (cell_dist hi hj)
      nlinarith only [hup, hSep i j hne, sq_pos_of_pos hr]
    simpa using Fintype.card_le_of_injective f hinj
  have hOne : SquareCount s r 1 := by
    refine ⟨fun _ => 0, ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    intro i
    simpa [originCell] using hs
  let m := Nat.findGreatest (SquareCount s r) F.card
  have hm : 1 ≤ m := Nat.le_findGreatest (upper _ hOne) hOne
  exact ⟨m, hm, Nat.findGreatest_spec (upper _ hOne) hOne,
    fun n hn => Nat.le_findGreatest (upper n hn) hn⟩

/-- At most the optimal square count can lie in each covering cell. -/
lemma covered_count_bound {s r : ℝ} {F : Finset Cell} {m n : ℕ}
    (hmax : ∀ k, SquareCount s r k → k ≤ m) (p : Fin n → Plane)
    (hp : ∀ i, p i ∈ cells s F) (hSep : Separated r p) : n ≤ F.card * m := by
  classical
  obtain ⟨f, hf⟩ := assign_cells p hp
  by_contra! hN
  obtain ⟨k, hk⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f
    (show Fintype.card ↥F * m < Fintype.card (Fin n) by simpa using hN)
  let G := Finset.univ.filter (fun i => f i = k)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  have he (i : Fin G.card) : f (e i).val = k := (Finset.mem_filter.mp (e i).property).2
  let q (i : Fin G.card) := p (e i).val - offset s k.val
  have hq : SquareCount s r G.card := by
    refine ⟨q, ?_, ?_⟩
    · intro i
      have hmem := hf (e i).val
      rw [he i] at hmem
      exact subtract_offset_mem (halfCell_sub_full s k.val hmem)
    · intro i j hij
      change (2 * r) ^ 2 ≤ sepSq (p (e i).val - offset s k.val) (p (e j).val - offset s k.val)
      rw [sepSq_sub_right]
      exact hSep _ _ (fun h => hij (e.injective (Subtype.ext h)))
  exact (not_lt_of_ge (hmax _ hq)) hk

lemma offset_coord_sep {b s : ℝ} (hb : 0 ≤ b) {i j : ℤ} (hij : i ≠ j)
    {x y : ℝ} (hx : x ∈ Icc 0 s) (hy : y ∈ Icc 0 s) :
    b - s ≤ |(lo b i + x) - (lo b j + y)| := by
  rcases lt_or_gt_of_ne hij with (h | h)
  · have hgap := lo_le hb (Int.add_one_le_iff.mpr h)
    rw [← lo_add_one] at hgap
    exact (show b - s ≤ -((lo b i + x) - (lo b j + y)) by
      linarith [hx.2, hy.1]).trans (neg_le_abs _)
  · have hgap := lo_le hb (Int.add_one_le_iff.mpr h)
    rw [← lo_add_one] at hgap
    exact (show b - s ≤ (lo b i + x) - (lo b j + y) by
      linarith [hx.1, hy.2]).trans (le_abs_self _)

def copied {m : ℕ} {F : Finset Cell} (b : ℝ) (p : Fin m → Plane)
    (i : ↥F × Fin m) : Plane := offset b i.1.val + p i.2

/-- Replicate the same pattern in larger cells, leaving clearance at the edges. -/
lemma copied_sep {s b r : ℝ} {m : ℕ} {F : Finset Cell} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hrb : 2 * r ≤ b - s) {p : Fin m → Plane} (hp : ∀ i, p i ∈ fullCell s (0, 0))
    (hSep : Separated r p) : Separated r (copied (F := F) b p) := by
  rintro ⟨k, i⟩ ⟨j, l⟩ hne
  change (2 * r) ^ 2 ≤ sepSq (offset b k.val + p i) (offset b j.val + p l)
  by_cases hk : k = j
  · subst j
    rw [sepSq_add_left]
    exact hSep i l (fun h => hne (Prod.ext rfl h))
  have hi := originCell.mp (hp i)
  have hl := originCell.mp (hp l)
  have hsq {x : ℝ} (hx : b - s ≤ |x|) : (2 * r) ^ 2 ≤ x ^ 2 := by
    simpa only [← pow_two, sq_abs] using
      mul_self_le_mul_self (show 0 ≤ 2 * r by positivity) (hrb.trans hx)
  by_cases h₁ : k.val.1 = j.val.1
  · have h₂ : k.val.2 ≠ j.val.2 := fun h => hk (Subtype.ext (Prod.ext h₁ h))
    have h := hsq (offset_coord_sep hb h₂ hi.2 hl.2)
    exact h.trans (le_add_of_nonneg_left (sq_nonneg _))
  · have h := hsq (offset_coord_sep hb h₁ hi.1 hl.1)
    exact h.trans (le_add_of_nonneg_right (sq_nonneg _))

lemma continuous_radiusOf : Continuous radiusOf := by
  have he (p : Plane) : radiusOf p = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    rw [← radiusOf_sq, Real.sqrt_sq (radiusOf_nn _)]
  rw [funext he]
  fun_prop

lemma major_cells_clearance {b : ℝ} {A : Finset Cell}
    (hA : ∀ k ∈ A, fullCell b k ⊆ majorDomain) :
    ∃ δ > 0, ∀ k ∈ A, ∀ p ∈ fullCell b k, radiusOf p + δ ≤ 1 := by
  let K : Set Plane := ⋃ k ∈ A, fullCell b k
  have hK : IsCompact K := A.finite_toSet.isCompact_biUnion (fun k _ => fullCell_compact b k)
  by_cases h : K.Nonempty
  · obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn h continuous_radiusOf.continuousOn
    obtain ⟨k, hk, hqk⟩ : ∃ k ∈ A, q ∈ fullCell b k := by
      simpa [K] using hq
    refine ⟨1 - radiusOf q, sub_pos.mpr (radiusOf_lt (hA k hk hqk)), ?_⟩
    intro j hj p hp
    have hpK : p ∈ K := mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hp⟩⟩
    have hpq : radiusOf p ≤ radiusOf q := hmax hpK
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro j hj p hp
    exact (h ⟨p, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hp⟩⟩⟩).elim

end CylinderPacking
end

open CylinderPacking OMA.S_mo_382533

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382533.main) := by
  intro claim
  have hS : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hL : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨ε, hε, hBundle⟩ := claim (Real.sqrt 2) le_rfl sqrt_two_lt_two.le
  obtain ⟨s, b, F, A, B, hs, hsb, hF, hA, hB, hGap⟩ := grids_of_area_gap
  obtain ⟨δ, hδ, hClear⟩ := major_cells_clearance hA
  have hbound : 0 < min (d ^ 4) (min δ (min ((b - s) / 2) (min (ε * Real.sqrt 2) (Real.sqrt 2)))) :=
    lt_min (by norm_num [d]) (lt_min hδ (lt_min (by linarith) (lt_min (mul_pos hε hS) hS)))
  obtain ⟨r, hr, hlim⟩ := exists_between hbound
  simp only [lt_min_iff] at hlim
  obtain ⟨hrD, hrδ, hrBs, hrε, hrS⟩ := hlim
  have hrb : 2 * r ≤ b - s := by linarith
  have hpos : 0 < (Real.sqrt 2)⁻¹ * r := mul_pos (inv_pos.mpr hS) hr
  have heps : (Real.sqrt 2)⁻¹ * r < ε := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_lt_iff₀ hS).mpr hrε
  have hsmall : (Real.sqrt 2)⁻¹ * r < 2 := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact ((div_lt_one hS).mpr hrS).trans (by norm_num)
  have hInvL : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    rw [mul_comm, ← div_eq_mul_inv, div_eq_iff hS.ne']
    exact hL.symm
  have hRmul : Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * r) = r := by
    rw [← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]
  obtain ⟨m, hm, ⟨p, hp, hSep⟩, hMax⟩ := max_square_count hs.le hr
  let a : ↥A × Fin m → Plane := copied b p
  let c : ↥B × Fin m → Plane := copied b p
  have ha (i : ↥A × Fin m) : a i ∈ fullCell b i.1.val := offset_mem hsb.le i.1.val (hp i.2)
  have hc (i : ↥B × Fin m) : c i ∈ fullCell b i.1.val := offset_mem hsb.le i.1.val (hp i.2)
  have hca (i : ↥A × Fin m) : radiusOf (a i) + r ≤ 1 := by
    linarith only [hrδ, hClear i.1.val i.1.property (a i) (ha i)]
  have hn := assemble hr hrD.le a c
    (fun i => hA i.1.val i.1.property (ha i)) hca
    (fun i => hB i.1.val i.1.property (hc i))
    (copied_sep (hs.trans hsb).le hr.le hrb hp hSep)
    (copied_sep (hs.trans hsb).le hr.le hrb hp hSep)
  let I := (↥A × Fin m) ⊕ (↥B × Fin m) ⊕ (↥B × Fin m)
  let e := (Fintype.equivFin I).symm
  have hN := scale_pack (inv_pos.mpr hS) (pack_reindex hn e.toEmbedding)
  rw [inv_mul_cancel₀ hS.ne', hInvL] at hN
  obtain ⟨u, centers, hu, heq, hpar⟩ := hBundle _ hpos hsmall heps _ _ _ hN
  have hParScaled := scale_pack hS
    (show PackIn 1 (Real.sqrt 2) ((Real.sqrt 2)⁻¹ * r) centers (fun _ => u) from hpar)
  rw [mul_one, hL, hRmul] at hParScaled
  have heqScaled (i : Fin (Fintype.card I)) : axial u (Real.sqrt 2 • centers i) = 0 := by
    rw [axial_smul]
    change Real.sqrt 2 * inner ℝ (centers i) u = 0
    rw [heq i, mul_zero]
  obtain ⟨q, hq, hSepQ⟩ := parallel_to_disk hr.le hu heqScaled hParScaled
  have hUpper := covered_count_bound hMax q (fun i => hF (hq i)) hSepQ
  have hCard : Fintype.card I = (A.card + 2 * B.card) * m := by
    simp [I, Nat.add_mul, two_mul]
  have hLower : F.card * m < Fintype.card I := by
    rw [hCard]
    exact Nat.mul_lt_mul_of_pos_right hGap hm
  exact (not_lt_of_ge hUpper) hLower
