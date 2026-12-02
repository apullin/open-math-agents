import OMAStatements.S_mo_423942

/-!
The pair of radii 49/100 and 1 yields only acute triangles with sides in (1, 2].
Their radii and any one side length determine the remaining sides up to exchange.
The local tiling argument is inspired by Theorems 5 and 7 of Andrey Kupavskii,
János Pach, and Gábor Tardos, Tilings with noncongruent triangles,
https://arxiv.org/abs/1711.04504.
-/

open Set Affine EuclideanGeometry Filter
open scoped Topology RealInnerProductSpace BigOperators

noncomputable section
namespace OMA423942

/- Barycentric coordinates and planar identities. -/

abbrev E := OMA.S_mo_423942.Plane
abbrev T := Affine.Triangle ℝ E
abbrev F := Fin 3

theorem rankE : Module.finrank ℝ E = 2 := by simp [E, OMA.S_mo_423942.Plane]

def basis (t : T) : AffineBasis F ℝ E :=
  ⟨t.points, t.independent, t.span_eq_top rankE⟩

def coord (t : T) (i : F) : E →ᵃ[ℝ] ℝ := (basis t).coord i

@[simp] theorem basis_point (t : T) (i : F) : basis t i = t.points i := rfl

@[simp] theorem coord_self (t : T) (i : F) : coord t i (t.points i) = 1 :=
  (basis t).coord_apply_eq i

theorem coord_other (t : T) {i j : F} (h : i ≠ j) : coord t i (t.points j) = 0 :=
  (basis t).coord_apply_ne h

theorem coord_sum (t : T) (p : E) : ∑ i, coord t i p = 1 :=
  (basis t).sum_coord_apply_eq_one p

theorem coord_repr (t : T) (p : E) : ∑ i, coord t i p • t.points i = p :=
  (basis t).linear_combination_coord_eq_self p

theorem coord_ext (t : T) {p q : E} (h : ∀ i, coord t i p = coord t i q) : p = q :=
  (basis t).ext_elem h

theorem memC {t : T} {p : E} : p ∈ t.closedInterior ↔ ∀ i, 0 ≤ coord t i p := by
  nth_rw 1 [← (basis t).affineCombination_coord_eq_self p]
  rw [show Finset.univ.affineCombination ℝ (basis t) (fun i => (basis t).coord i p) =
    Finset.univ.affineCombination ℝ t.points (fun i => coord t i p) from rfl,
    t.affineCombination_mem_closedInterior_iff (coord_sum t p)]
  refine ⟨fun h i => (h i).1, fun h i => ⟨h i, ?_⟩⟩
  rw [← coord_sum t p]
  exact Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)

theorem memI {t : T} {p : E} : p ∈ t.interior ↔ ∀ i, 0 < coord t i p := by
  nth_rw 1 [← (basis t).affineCombination_coord_eq_self p]
  rw [show Finset.univ.affineCombination ℝ (basis t) (fun i => (basis t).coord i p) =
    Finset.univ.affineCombination ℝ t.points (fun i => coord t i p) from rfl,
    t.affineCombination_mem_interior_iff (coord_sum t p)]
  refine ⟨fun h i => (h i).1, fun h i => ⟨h i, ?_⟩⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have he := Finset.sum_erase_add (s := Finset.univ) (f := fun i => coord t i p)
    (Finset.mem_univ i)
  rw [coord_sum] at he
  have hp : 0 < ∑ k ∈ Finset.univ.erase i, coord t k p :=
    (h j).trans_le (Finset.single_le_sum (fun k _ => (h k).le)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
  linarith

theorem co_line (t : T) (i : F) (p q : E) (s : ℝ) :
    coord t i (AffineMap.lineMap p q s) = (1-s)*coord t i p + s*coord t i q := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  rfl

theorem co_step (t : T) (i : F) (p v : E) (s : ℝ) :
    coord t i (p + s • v) = coord t i p + s * (coord t i).linear v := by
  rw [add_comm, ← vadd_eq_add, AffineMap.map_vadd, map_smul, vadd_eq_add, smul_eq_mul, add_comm]

theorem coord_open (t : T) : IsOpen t.interior := by
  have h : t.interior = ⋂ i, {p | 0 < coord t i p} := by ext p; simp [memI]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (coord t i).continuous_of_finiteDimensional

theorem coord_step_small (t : T) (p v : E)
    (h : ∀ i, coord t i p = 0 → 0 < (coord t i).linear v)
    (hp : p ∈ t.closedInterior) :
    ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), p + s • v ∈ t.interior := by
  rw [Filter.Eventually, show {s : ℝ | p + s • v ∈ t.interior} =
      ⋂ i : F, {s | 0 < coord t i (p + s • v)} by ext s; simp [memI]]
  apply Filter.iInter_mem.mpr
  intro i
  rcases (memC.mp hp i).eq_or_lt with heq | hpos
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [co_step, heq.symm] using mul_pos (show 0 < s from hs) (h i heq.symm)
  · apply mem_nhdsWithin_of_mem_nhds
    apply IsOpen.mem_nhds _ (by simpa using hpos)
    exact isOpen_lt continuous_const ((coord t i).continuous_of_finiteDimensional.comp
      (continuous_const.add (continuous_id.smul continuous_const)))

def perm3 (i j k : F) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : F ≃ F :=
  Equiv.ofBijective ![i, j, k] (Finite.injective_iff_bijective.mp (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one]))

@[simp] theorem perm3_zero (i j k : F) (hij hik hjk) :
    perm3 i j k hij hik hjk 0 = i := rfl
@[simp] theorem perm3_one (i j k : F) (hij hik hjk) :
    perm3 i j k hij hik hjk 1 = j := rfl
@[simp] theorem perm3_two (i j k : F) (hij hik hjk) :
    perm3 i j k hij hik hjk 2 = k := rfl

theorem exists_third {i j : F} (h : i ≠ j) : ∃ k : F, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

theorem normE (x : E) : ‖x‖ ^ 2 = (x 0)^2 + (x 1)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem innerE (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

theorem distE (x y : E) : dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [dist_eq_norm_sub, normE]
  rfl

def cross (x y : E) : ℝ := x 0 * y 1 - x 1 * y 0

def perp (x : E) : E := WithLp.toLp 2 ![- x 1, x 0]

@[simp] theorem perp_zero (v : E) : perp v 0 = -v 1 := rfl
@[simp] theorem perp_one (v : E) : perp v 1 = v 0 := rfl

theorem inner_perp (v w : E) : ⟪perp v, w⟫ = cross v w := by
  simp [innerE, cross]
  ring

theorem sum_order {A : Type*} [AddCommMonoid A] (f : F → A)
    {i j k : F} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ l, f l) = f i + f j + f k := by
  rw [← Equiv.sum_comp (perm3 i j k hij hik hjk) f, Fin.sum_univ_three]
  simp [add_assoc]

theorem three_cases (l : F) {i j k : F} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    l = i ∨ l = j ∨ l = k := by
  obtain ⟨a, rfl⟩ := (perm3 i j k hij hik hjk).surjective l
  fin_cases a <;> simp

theorem co_eval (t : T) (f : E →ᵃ[ℝ] ℝ) (x : E) :
    f x = ∑ i, coord t i x * f (t.points i) := by
  have h : Finset.univ.affineCombination ℝ t.points (fun i => coord t i x) = x :=
    (basis t).affineCombination_coord_eq_self x
  nth_rw 1 [← h, Finset.map_affineCombination _ _ _ (coord_sum t x) f,
    Finset.univ.affineCombination_eq_linear_combination _ _ (coord_sum t x)]
  rfl

theorem co_sub (t : T) (i : F) (x y : E) :
    (coord t i).linear (x - y) = coord t i x - coord t i y :=
  (coord t i).linearMap_vsub x y

theorem co_signed (t : T) (i : F) (p : E) :
    t.signedInfDist i p = coord t i p * t.height i := by
  have h : Finset.univ.affineCombination ℝ t.points (fun i => coord t i p) = p :=
    (basis t).affineCombination_coord_eq_self p
  nth_rw 1 [← h, t.signedInfDist_affineCombination i (coord_sum t p)]
  rw [Affine.Simplex.height, Affine.Simplex.altitudeFoot, dist_eq_norm_vsub]

theorem face_line {t : T} {i j k : F} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {p : E} (hp : coord t k p = 0) :
    p = AffineMap.lineMap (t.points i) (t.points j) (coord t j p) := by
  have hs := coord_sum t p
  rw [sum_order _ hij hik hjk, hp, add_zero] at hs
  apply coord_ext t
  intro l
  rcases three_cases l hij hik hjk with rfl | rfl | rfl
  · rw [co_line, coord_self, coord_other t hij]
    linarith
  · rw [co_line, coord_other t hij.symm, coord_self]; ring
  · rw [co_line, hp, coord_other t hik.symm, coord_other t hjk.symm]; ring

theorem cross_sub_mul (d a b : E) (c : ℝ) :
    cross d (a + c • b) = cross d a + c * cross d b := by
  simp [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem cross_eq_coord {t : T} {i j k : F} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : E) :
    cross (t.points j - t.points i) (p - t.points i) =
      coord t k p * cross (t.points j - t.points i) (t.points k - t.points i) := by
  have hw := coord_sum t p
  have hv := coord_repr t p
  rw [sum_order _ hij hik hjk] at hw hv
  have hvec : p - t.points i = coord t j p • (t.points j - t.points i) +
      coord t k p • (t.points k - t.points i) := by
    nth_rw 1 [← hv]
    ext l
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (t.points i l) * hw
  rw [hvec, cross_sub_mul]
  simp [cross, PiLp.smul_apply, smul_eq_mul]
  ring

theorem cross_perp (v : E) : cross v (perp v) = ‖v‖ ^ 2 := by
  simp [cross, normE]
  ring

theorem lagrange2 (v w : E) : cross v w ^ 2 + ⟪v, w⟫ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  simp [cross, normE, innerE]
  ring

/- Geometry of triangles with the chosen radii. -/

theorem sd_lips (t : T) (i : F) (x y : E) :
    |t.signedInfDist i x - t.signedInfDist i y| ≤ dist x y := by
  rw [Affine.Simplex.signedInfDist]
  simp only [AffineSubspace.signedInfDist_def, signedDist_triangle_left]
  rw [dist_comm]
  exact abs_signedDist_le_dist _ _ _

theorem in_ball (t : T) : Metric.ball t.incenter t.inradius ⊆ t.interior := by
  intro x hx
  rw [memI]
  intro i
  have h := (sd_lips t i x t.incenter).trans_lt hx
  rw [t.signedInfDist_incenter, abs_lt] at h
  have hp : 0 < t.signedInfDist i x := by linarith [h.1]
  rw [co_signed] at hp
  exact pos_of_mul_pos_left hp (t.height_pos i).le

theorem bound_C {t : T} {x : E} (hx : x ∈ t.closedInterior) :
    x ∈ Metric.closedBall t.circumcenter t.circumradius := by
  rw [← t.convexHull_eq_closedInterior] at hx
  apply convexHull_min _ (convex_closedBall t.circumcenter t.circumradius) hx
  rintro y ⟨i, rfl⟩
  exact Metric.mem_closedBall.mpr (t.dist_circumcenter_eq_circumradius i).le

theorem side_le (t : T) (i j : F) :
    dist (t.points i) (t.points j) ≤ t.circumradius + t.circumradius := by
  simpa using dist_triangle (t.points i) t.circumcenter (t.points j)

theorem face_span (t : T) {i j k : F} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    affineSpan ℝ (Set.range (t.faceOpposite k).points) =
      affineSpan ℝ ({t.points i, t.points j} : Set E) := by
  rw [t.range_faceOpposite_points]
  congr 1
  ext x
  simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rcases three_cases l hij hik hjk with (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hl rfl).elim
  · rintro (rfl | rfl)
    · exact ⟨i, hik, rfl⟩
    · exact ⟨j, hjk, rfl⟩

theorem signed_face_sq (t : T) {i j k : F} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : E) :
    (t.signedInfDist k x)^2 * dist (t.points i) (t.points j)^2 =
      cross (t.points j - t.points i) (x - t.points i) ^ 2 := by
  let A : AffineSubspace ℝ E := affineSpan ℝ (Set.range (t.faceOpposite k).points)
  let f : E := orthogonalProjection A x
  let d : E := t.points j - t.points i
  have hpi : t.points i ∈ A := by
    dsimp [A]
    rw [face_span t hij hik hjk]
    exact left_mem_affineSpan_pair _ _ _
  have hpj : t.points j ∈ A := by
    dsimp [A]
    rw [face_span t hij hik hjk]
    exact right_mem_affineSpan_pair _ _ _
  have hd : d ∈ A.direction := A.vsub_mem_direction hpj hpi
  have hf : f ∈ A := orthogonalProjection_mem x
  have hortho : ⟪d, x - f⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hd
      (vsub_orthogonalProjection_mem_direction_orthogonal A x)
  have hfl : f ∈ affineSpan ℝ ({t.points i, t.points j} : Set E) := by
    rwa [← face_span t hij hik hjk]
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hfl
  have hsf : f = s • d + t.points i := by
    rw [← AffineMap.lineMap_apply_module']
    exact hs.symm
  have hcross : cross d (x - t.points i) = cross d (x - f) := by
    rw [hsf]
    simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [d]
    try simp only [PiLp.sub_apply]
    ring
  have hnorm := t.abs_signedInfDist_eq_dist_of_mem_affineSpan_range k
    (show x ∈ affineSpan ℝ (range t.points) from by rw [t.span_eq_top rankE]; trivial)
  change |t.signedInfDist k x| = dist x f at hnorm
  rw [dist_eq_norm_sub] at hnorm
  have hsq := lagrange2 d (x - f)
  rw [hortho, zero_pow (by decide : 2 ≠ 0), add_zero, ← hnorm, sq_abs] at hsq
  rw [← hcross] at hsq
  have hdc : ‖d‖ = dist (t.points i) (t.points j) := by
    rw [dist_comm, dist_eq_norm_sub]
  rw [hdc] at hsq
  rw [mul_comm]
  exact hsq.symm

theorem polarization2 (x y z : E) :
    2 * ⟪y - x, z - x⟫ = dist x y ^ 2 + dist x z ^ 2 - dist y z ^ 2 := by
  simp only [innerE, distE, PiLp.sub_apply]
  ring

theorem chord_inner (p q o : E) (h : dist p o = dist q o) :
    ⟪q - p, o - p⟫ = dist p q ^ 2 / 2 := by
  have hl := polarization2 p q o
  rw [h, add_sub_cancel_right] at hl
  linarith

theorem circle_det_algebra (u v w : E) :
    cross u v ^ 2 * ‖w‖^2 =
      ⟪u, w⟫^2 * ‖v‖^2 + ⟪v, w⟫^2 * ‖u‖^2 - 2 * ⟪u, w⟫ * ⟪v, w⟫ * ⟪u, v⟫ := by
  simp only [cross, normE, innerE]
  ring

theorem circle_det (p q z o : E) (hp : dist p o = 1) (hq : dist q o = 1) (hz : dist z o = 1) :
    4 * cross (q-p) (z-p)^2 = dist p q ^ 2 * dist p z ^ 2 * dist q z ^ 2 := by
  have h := circle_det_algebra (q-p) (z-p) (o-p)
  have hn (a b : E) : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm_sub]
  simp only [hn] at h
  rw [hp, one_pow, mul_one, chord_inner p q o (hp.trans hq.symm),
    chord_inner p z o (hp.trans hz.symm),
    show ⟪q-p, z-p⟫ = (dist p q ^ 2 + dist p z ^ 2 - dist q z ^ 2) / 2 by
      linarith [polarization2 p q z]] at h
  linear_combination 4 * h

theorem height_mul_two (t : T) (hR : t.circumradius = 1) {i j k : F}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    2 * t.height k = dist (t.points i) (t.points k) * dist (t.points j) (t.points k) := by
  have hc := circle_det (t.points i) (t.points j) (t.points k) t.circumcenter
    ((t.dist_circumcenter_eq_circumradius i).trans hR)
    ((t.dist_circumcenter_eq_circumradius j).trans hR)
    ((t.dist_circumcenter_eq_circumradius k).trans hR)
  have hs := signed_face_sq t hij hik hjk (t.points k)
  rw [co_signed, coord_self, one_mul] at hs
  have h : (dist (t.points i) (t.points j) * (2 * t.height k))^2 =
      (dist (t.points i) (t.points j) *
        (dist (t.points i) (t.points k) * dist (t.points j) (t.points k)))^2 := by
    linear_combination 4 * hs + hc
  exact mul_left_cancel₀ (dist_ne_zero.mpr (t.independent.injective.ne hij))
    ((sq_eq_sq₀ (by positivity) (by positivity)).mp h)

def a (t : T) := dist (t.points 1) (t.points 2)
def b (t : T) := dist (t.points 2) (t.points 0)
def c (t : T) := dist (t.points 0) (t.points 1)
def per (t : T) := a t + b t + c t

theorem a_pos (t : T) : 0 < a t := dist_pos.mpr (t.independent.injective.ne (by decide))
theorem b_pos (t : T) : 0 < b t := dist_pos.mpr (t.independent.injective.ne (by decide))
theorem c_pos (t : T) : 0 < c t := dist_pos.mpr (t.independent.injective.ne (by decide))
theorem per_pos (t : T) : 0 < per t := by unfold per; linarith [a_pos t, b_pos t, c_pos t]

theorem incenter_weights (t : T) (hR : t.circumradius = 1) :
    coord t 0 t.incenter = a t / per t ∧
    coord t 1 t.incenter = b t / per t ∧
    coord t 2 t.incenter = c t / per t ∧
    a t * b t * c t = 2 * t.inradius * per t := by
  have h0 := height_mul_two t hR (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide)
  have h1 := height_mul_two t hR (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)
  have h2 := height_mul_two t hR (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
  rw [dist_comm (t.points 1) (t.points 0)] at h0
  rw [dist_comm (t.points 2) (t.points 1)] at h1
  rw [dist_comm (t.points 0) (t.points 2)] at h2
  change _ = c t * b t at h0
  change _ = a t * c t at h1
  change _ = b t * a t at h2
  have h (i : F) : coord t i t.incenter * t.height i = t.inradius :=
    (co_signed t i t.incenter).symm.trans (t.signedInfDist_incenter i)
  have h0' : (a t * b t * c t) * coord t 0 t.incenter = 2 * t.inradius * a t := by
    linear_combination -(a t * coord t 0 t.incenter) * h0 + (2 * a t) * h 0
  have h1' : (a t * b t * c t) * coord t 1 t.incenter = 2 * t.inradius * b t := by
    linear_combination -(b t * coord t 1 t.incenter) * h1 + (2 * b t) * h 1
  have h2' : (a t * b t * c t) * coord t 2 t.incenter = 2 * t.inradius * c t := by
    linear_combination -(c t * coord t 2 t.incenter) * h2 + (2 * c t) * h 2
  have hsum := coord_sum t t.incenter
  rw [Fin.sum_univ_three] at hsum
  have he : a t * b t * c t = 2 * t.inradius * per t := by
    unfold per
    linear_combination h0' + h1' + h2' - (a t * b t * c t) * hsum
  have hmult (i : F) (x : ℝ)
      (hi : a t * b t * c t * coord t i t.incenter = 2 * t.inradius * x) :
      coord t i t.incenter = x / per t := by
    rw [eq_div_iff (per_pos t).ne']
    rw [he] at hi
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) t.inradius_pos.ne')
    linear_combination hi
  exact ⟨hmult 0 _ h0', hmult 1 _ h1', hmult 2 _ h2', he⟩

theorem variance_scalar (p q z o w x y : ℝ) (hs : w+x+y=1) :
    (w*p+x*q+y*z-o)^2 =
      w*(p-o)^2+x*(q-o)^2+y*(z-o)^2
        - (w*x*(p-q)^2 + x*y*(q-z)^2 + y*w*(z-p)^2) := by
  linear_combination
    (w * p^2 + x*q^2 + y*z^2 - o^2) * hs

theorem variance2 (p q z o : E) (w x y : ℝ) (hs : w+x+y=1) :
    dist (w • p + x • q + y • z) o ^ 2 =
      w * dist p o^2 + x * dist q o^2 + y * dist z o^2 -
        (w*x*dist p q^2 + x*y*dist q z^2 + y*w*dist z p^2) := by
  simp only [distE, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination variance_scalar (p 0) (q 0) (z 0) (o 0) w x y hs +
    variance_scalar (p 1) (q 1) (z 1) (o 1) w x y hs

/-- Euler’s incenter formula for unit circumradius. -/
theorem euler_unit (t : T) (hR : t.circumradius = 1) :
    dist t.incenter t.circumcenter ^ 2 = 1 - 2 * t.inradius := by
  obtain ⟨h0,h1,h2,hprod⟩ := incenter_weights t hR
  have hw := coord_sum t t.incenter
  have hx := coord_repr t t.incenter
  simp only [Fin.sum_univ_three, h0, h1, h2] at hw hx
  have hv := variance2 (t.points 0) (t.points 1) (t.points 2) t.circumcenter
    (a t / per t) (b t / per t) (c t / per t) (by linarith [hw])
  rw [hx] at hv
  simp only [t.dist_circumcenter_eq_circumradius, hR, one_pow, mul_one] at hv
  change _ = _ - (a t / per t * (b t / per t) * c t ^ 2 +
    b t / per t * (c t / per t) * a t ^ 2 +
    c t / per t * (a t / per t) * b t ^ 2) at hv
  rw [hw] at hv
  have h : a t / per t * (b t / per t) * c t ^ 2 +
      b t / per t * (c t / per t) * a t ^ 2 +
      c t / per t * (a t / per t) * b t ^ 2 = 2 * t.inradius := by
    field_simp [(per_pos t).ne']
    unfold per at hprod ⊢
    linear_combination (a t + b t + c t) * hprod
  rwa [h] at hv

theorem side_sq_eq (t : T) (hR : t.circumradius = 1) {i j k : F}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dist (t.points i) (t.points j)^2 = 4 * (1 - (t.signedInfDist k t.circumcenter)^2) := by
  let d := dist (t.points i) (t.points j)
  have hd : d ≠ 0 := dist_ne_zero.mpr (t.independent.injective.ne hij)
  have hs := signed_face_sq t hij hik hjk t.circumcenter
  have hl := lagrange2 (t.points j - t.points i) (t.circumcenter - t.points i)
  rw [← hs, chord_inner _ _ _ (by simp), ← dist_eq_norm_sub, ← dist_eq_norm_sub,
    dist_comm (t.points j) (t.points i), dist_comm t.circumcenter (t.points i),
    t.dist_circumcenter_eq_circumradius, hR, one_pow, mul_one] at hl
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  change d^2 * d^2 = _
  linear_combination 4 * hl

theorem side_sq_gt_two (t : T) (hr : t.inradius = 49/100) (hR : t.circumradius = 1)
    {i j : F} (hij : i ≠ j) : 2 < dist (t.points i) (t.points j)^2 := by
  obtain ⟨k,hik,hjk⟩ := exists_third hij
  have he := euler_unit t hR
  rw [hr] at he
  have hD : dist t.incenter t.circumcenter < 1/5 := by
    by_contra! hh
    nlinarith [sq_nonneg (dist t.incenter t.circumcenter - 1/5)]
  have h := (sd_lips t k t.circumcenter t.incenter).trans_lt (by rwa [dist_comm])
  rw [t.signedInfDist_incenter, hr, abs_lt] at h
  have hl : 0 < t.signedInfDist k t.circumcenter := by linarith [h.1]
  have hu : t.signedInfDist k t.circumcenter < 7/10 := by linarith [h.2]
  have hsq : (t.signedInfDist k t.circumcenter)^2 < (7/10 : ℝ)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 7/10 + t.signedInfDist k t.circumcenter by linarith)]
  linarith [side_sq_eq t hR hij hik hjk]

theorem side_gt_one (t : T) (hr : t.inradius = 49/100) (hR : t.circumradius = 1)
    {i j : F} (hij : i ≠ j) : 1 < dist (t.points i) (t.points j) := by
  have h := side_sq_gt_two t hr hR hij
  by_contra! hle
  nlinarith [mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ 1 + dist (t.points i) (t.points j) by positivity)]

theorem acute_unit (t : T) (hr : t.inradius = 49/100) (hR : t.circumradius = 1)
    {i j k : F} (hij : i ≠ j) (hik : i ≠ k) :
    0 < ⟪t.points j - t.points i, t.points k - t.points i⟫ := by
  have h := polarization2 (t.points i) (t.points j) (t.points k)
  have hj := side_sq_gt_two t hr hR hij
  have hk := side_sq_gt_two t hr hR hik
  have hle := side_le t j k
  rw [hR] at hle
  nlinarith [mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ 1 + 1 + dist (t.points j) (t.points k) by positivity)]

/- Rigidity from a common side length. -/

def cos0 (t : T) : ℝ :=
  ⟪t.points 1 - t.points 0, t.points 2 - t.points 0⟫ / (b t * c t)

/-- The cosine and the sum of the other sides are determined by the base and the radii. -/
theorem cos0_properties (t : T) (hr : t.inradius = 49/100) (hR : t.circumradius = 1) :
    0 < cos0 t ∧ 4 * cos0 t ^ 2 + a t ^ 2 = 4 ∧
      a t * (b t + c t - a t) = 4 * t.inradius * (1 + cos0 t) := by
  have hbc := mul_pos (b_pos t) (c_pos t)
  have hx : b t * c t * cos0 t = ⟪t.points 1 - t.points 0, t.points 2 - t.points 0⟫ := by
    rw [cos0, mul_div_cancel₀ _ hbc.ne']
  refine ⟨div_pos (acute_unit t hr hR (i:=0) (j:=1) (k:=2) (by decide) (by decide)) hbc,
    ?_, ?_⟩
  · have hL := lagrange2 (t.points 1-t.points 0) (t.points 2-t.points 0)
    rw [← hx, ← dist_eq_norm_sub, ← dist_eq_norm_sub,
      dist_comm (t.points 1) (t.points 0)] at hL
    change _ = c t ^ 2 * b t ^ 2 at hL
    have hD := circle_det (t.points 0) (t.points 1) (t.points 2) t.circumcenter
      ((t.dist_circumcenter_eq_circumradius 0).trans hR)
      ((t.dist_circumcenter_eq_circumradius 1).trans hR)
      ((t.dist_circumcenter_eq_circumradius 2).trans hR)
    rw [dist_comm (t.points 0) (t.points 2)] at hD
    change _ = c t ^ 2 * b t ^ 2 * a t ^ 2 at hD
    apply mul_left_cancel₀ (pow_ne_zero 2 hbc.ne')
    linear_combination 4 * hL - hD
  · have hP := polarization2 (t.points 0) (t.points 1) (t.points 2)
    rw [← hx, dist_comm (t.points 0) (t.points 2)] at hP
    change _ = c t ^ 2 + b t ^ 2 - a t ^ 2 at hP
    have hprod := (incenter_weights t hR).2.2.2
    apply mul_left_cancel₀ (per_pos t).ne'
    unfold per at hprod ⊢
    linear_combination -a t * hP + 2 * (1 + cos0 t) * hprod

theorem matching_lengths (t u : T) (ht : t.inradius = 49/100) (hu : u.inradius = 49/100)
    (htR : t.circumradius = 1) (huR : u.circumradius = 1) (h : a t = a u) :
    (b t = b u ∧ c t = c u) ∨ (b t = c u ∧ c t = b u) := by
  obtain ⟨h1,h2,h3⟩ := cos0_properties t ht htR
  obtain ⟨g1,g2,g3⟩ := cos0_properties u hu huR
  have hc : cos0 t = cos0 u := (sq_eq_sq₀ h1.le g1.le).mp (by
    rw [← h] at g2
    linarith only [h2,g2])
  rw [← h, ← hc, hu, ← ht] at g3
  have hsum : b t + c t = b u + c u := by
    apply mul_left_cancel₀ (a_pos t).ne'
    linear_combination h3 - g3
  have hper : per t = per u := by
    unfold per
    linarith only [h,hsum]
  have hprod : b t * c t = b u * c u := by
    have e1 := (incenter_weights t htR).2.2.2
    have e2 := (incenter_weights u huR).2.2.2
    rw [← h, ← hper, hu, ← ht] at e2
    apply mul_left_cancel₀ (a_pos t).ne'
    linear_combination e1 - e2
  have hf : (b t-b u)*(b t-c u)=0 := by
    linear_combination b t * hsum - hprod
  rcases mul_eq_zero.mp hf with hd | hd
  · exact Or.inl ⟨sub_eq_zero.mp hd, by linarith only [hsum,hd]⟩
  · exact Or.inr ⟨sub_eq_zero.mp hd, by linarith only [hsum,hd]⟩

theorem isometry_of_distances (t u : T)
    (h : ∀ i j : F, dist (t.points i) (t.points j) = dist (u.points i) (u.points j)) :
    ∃ e : E ≃ᵢ E, e '' t.closedInterior = u.closedInterior := by
  let B := (basis t).basisOf 0
  let C := (basis u).basisOf 0
  let L : E ≃ₗ[ℝ] E := B.equiv C (Equiv.refl _)
  have hL i : L (B i) = C i := by
    change B.equiv C (Equiv.refl _) (B i) = C i
    simp only [Module.Basis.equiv_apply, Equiv.refl_apply]
  have hgram (i j : {i : F // i ≠ 0}) : ⟪L (B i), L (B j)⟫ = ⟪B i, B j⟫ := by
    rw [hL,hL]
    simp only [B, C, AffineBasis.basisOf_apply, basis_point, vsub_eq_sub]
    have h1 := polarization2 (t.points 0) (t.points i) (t.points j)
    have h2 := polarization2 (u.points 0) (u.points i) (u.points j)
    rw [h,h,h] at h1
    linarith only [h1,h2]
  have hInner (x y : E) : ⟪L x,L y⟫ = ⟪x,y⟫ := by
    rw [← B.sum_repr x, ← B.sum_repr y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hgram]
  let I : E ≃ₗᵢ[ℝ] E := ⟨L, fun x => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact hInner x x⟩
  let f : E ≃ᵃⁱ[ℝ] E := (AffineIsometryEquiv.vaddConst ℝ (t.points 0)).symm.trans
    (I.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (u.points 0)))
  have hf (i : F) : f (t.points i) = u.points i := by
    change L (t.points i - t.points 0) + u.points 0 = u.points i
    by_cases hi : i = 0
    · simp [hi]
    · have he := hL ⟨i,hi⟩
      simp only [B, C, AffineBasis.basisOf_apply, basis_point, vsub_eq_sub] at he
      rw [he, sub_add_cancel]
  refine ⟨f.toIsometryEquiv, ?_⟩
  let g := f.toAffineEquiv.toAffineMap
  have hg : Function.Injective g := f.injective
  have hM : t.map g hg = u := Simplex.ext hf
  rw [← hM, t.closedInterior_map hg]
  rfl

theorem sss (t u : T) (ha : a t = a u) (hb : b t = b u) (hc : c t = c u) :
    ∃ e : E ≃ᵢ E, e '' t.closedInterior = u.closedInterior := by
  apply isometry_of_distances
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact ha
    | exact hb
    | exact hc
    | rw [dist_comm (t.points _) (t.points _), dist_comm (u.points _) (u.points _)]
      first | exact ha | exact hb | exact hc
    | simp

theorem same_base (t u : T) (ht : t.inradius = 49/100) (hu : u.inradius = 49/100)
    (htR : t.circumradius = 1) (huR : u.circumradius = 1) (h : a t = a u) :
    ∃ e : E ≃ᵢ E, e '' t.closedInterior = u.closedInterior := by
  rcases matching_lengths t u ht hu htR huR h with ⟨hb,hc⟩ | ⟨hb,hc⟩
  · exact sss t u h hb hc
  · let U := u.reindex (Equiv.swap (1 : F) 2)
    have hswap0 : (Equiv.swap (1 : F) 2) 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hU0 : U.points 0 = u.points 0 := by simpa [U, Simplex.reindex_points] using congrArg u.points hswap0
    have hU1 : U.points 1 = u.points 2 := by simp [U, Simplex.reindex_points]
    have hU2 : U.points 2 = u.points 1 := by simp [U, Simplex.reindex_points]
    have haU : a U = a u := by unfold a; rw [hU1,hU2,dist_comm]
    have hbU : b U = c u := by unfold b c; rw [hU2,hU0,dist_comm]
    have hcU : c U = b u := by unfold c b; rw [hU0,hU1,dist_comm]
    simpa [U] using sss t U (h.trans haU.symm) (hb.trans hbU.symm) (hc.trans hcU.symm)

theorem same_side_length (t u : T) (ht : t.inradius = 49/100) (hu : u.inradius = 49/100)
    (htR : t.circumradius = 1) (huR : u.circumradius = 1) {i j k l : F}
    (hij : i ≠ j) (hkl : k ≠ l)
    (h : dist (t.points i) (t.points j) = dist (u.points k) (u.points l)) :
    ∃ e : E ≃ᵢ E, e '' t.closedInterior = u.closedInterior := by
  obtain ⟨m,him,hjm⟩ := exists_third hij
  obtain ⟨n,hkn,hln⟩ := exists_third hkl
  let P := (perm3 m i j him.symm hjm.symm hij).symm
  let Q := (perm3 n k l hkn.symm hln.symm hkl).symm
  have h' : a (t.reindex P) = a (u.reindex Q) := by
    simpa [a, Simplex.reindex_points, P, Q] using h
  simpa using same_base (t.reindex P) (u.reindex Q) (by simpa using ht) (by simpa using hu)
      (by simpa using htR) (by simpa using huR) h'

/- Local obstruction for acute tilings with short sides. -/

def OpenFace (t : T) (i : F) (x : E) : Prop :=
  coord t i x = 0 ∧ ∀ j, j ≠ i → 0 < coord t j x

theorem OpenFace.mem {t : T} {i : F} {x : E} (h : OpenFace t i x) : x ∈ t.closedInterior := by
  apply memC.mpr
  intro j
  by_cases hj : j = i
  · simp [hj, h.1]
  · exact (h.2 j hj).le

theorem OpenFace.index_unique {t : T} {i j : F} {x : E}
    (hi : OpenFace t i x) (hj : OpenFace t j x) : i = j := by
  by_contra hn
  exact (hi.2 j (Ne.symm hn)).ne' hj.1

theorem OpenFace.not_corner {t : T} {i : F} {x : E} (h : OpenFace t i x) (j : F) :
    x ≠ t.points j := by
  rintro rfl
  by_cases hji : j = i
  · subst j
    simpa using h.1
  · obtain ⟨k,hjk,hik⟩ := exists_third hji
    exact (h.2 k hik.symm).ne' (coord_other t hjk.symm)

theorem open_face_line {t : T} {i j k : F} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    OpenFace t k (AffineMap.lineMap (t.points i) (t.points j) s) := by
  refine ⟨?_, fun l hl => ?_⟩
  · rw [co_line, coord_other t hik.symm, coord_other t hjk.symm]; ring
  · rcases three_cases l hij hik hjk with rfl | rfl | rfl
    · rw [co_line, coord_self, coord_other t hij]
      linarith
    · rw [co_line, coord_other t hij.symm, coord_self]
      linarith
    · exact (hl rfl).elim

theorem OpenFace.param {t : T} {i j k : F} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : E} (hx : OpenFace t k x) :
    0 < coord t j x ∧ coord t j x < 1 := by
  have h := coord_sum t x
  rw [sum_order _ hij hik hjk, hx.1] at h
  exact ⟨hx.2 j hjk, by linarith [hx.2 i hik]⟩

theorem where_in_triangle {t : T} {x : E} (hx : x ∈ t.closedInterior) :
    x ∈ t.interior ∨ (∃ j, x = t.points j) ∨ (∃ k, OpenFace t k x) := by
  by_cases hi : x ∈ t.interior
  · exact Or.inl hi
  rw [memI, not_forall] at hi
  obtain ⟨k,hk⟩ := hi
  have hk0 : coord t k x = 0 := le_antisymm (le_of_not_gt hk) (memC.mp hx k)
  by_cases hh : ∀ j, j ≠ k → 0 < coord t j x
  · exact Or.inr (Or.inr ⟨k,hk0,hh⟩)
  push Not at hh
  obtain ⟨i,hik,hi⟩ := hh
  have hi0 : coord t i x = 0 := le_antisymm hi (memC.mp hx i)
  obtain ⟨j,hij,hkj⟩ := exists_third hik
  have h := coord_sum t x
  rw [sum_order _ hik hij hkj, hi0, hk0, zero_add, zero_add] at h
  refine Or.inr (Or.inl ⟨j, coord_ext t (fun l => ?_)⟩)
  rcases three_cases l hik hij hkj with rfl | rfl | rfl
  · rwa [coord_other t hij]
  · rwa [coord_other t hkj]
  · rwa [coord_self]

theorem ray_lim (p v : E) :
    Tendsto (fun s : ℝ => p + s • v) (𝓝[>] 0) (𝓝 p) := by
  have h : Continuous (fun s : ℝ => p + s • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h' : Tendsto (fun s : ℝ => p + s • v) (𝓝 (0 : ℝ)) (𝓝 p) := by
    simpa only [ContinuousAt, zero_smul, add_zero] using h.continuousAt (x := (0 : ℝ))
  exact h'.mono_left nhdsWithin_le_nhds

theorem mem_closure_I {t : T} {p : E} (hp : p ∈ t.closedInterior) :
    p ∈ closure t.interior := by
  refine mem_closure_of_tendsto (ray_lim p (t.incenter - p)) ?_
  apply coord_step_small t p _ _ hp
  intro i hi
  rw [co_sub, hi, sub_zero]
  exact memI.mp t.incenter_mem_interior i

theorem no_C_I {t u : T} {p : E} (hd : Disjoint t.interior u.interior)
    (ht : p ∈ t.closedInterior) (hu : p ∈ u.interior) : False := by
  obtain ⟨y,hyu,hyt⟩ := mem_closure_iff_nhds.mp (mem_closure_I ht)
    _ ((coord_open u).mem_nhds hu)
  exact Set.disjoint_left.mp hd hyt hyu

/-- All of a neighboring tile lies on the far side of an open edge it meets. -/
theorem opposite_half {t u : T} {i : F} {p : E} (ht : OpenFace t i p)
    (hu : p ∈ u.closedInterior) (hd : Disjoint t.interior u.interior)
    {x : E} (hx : x ∈ u.closedInterior) : coord t i x ≤ 0 := by
  by_contra! hpos
  obtain ⟨y, hy, hyu⟩ := mem_closure_iff_nhds.mp (mem_closure_I hx) {z | 0 < coord t i z}
    ((isOpen_lt continuous_const (coord t i).continuous_of_finiteDimensional).mem_nhds hpos)
  have hy' : 0 < coord t i y := hy
  have he₁ := coord_step_small t p (y-p) (fun j hj => by
    have hj' : j = i := by
      by_contra hn
      exact (ht.2 j hn).ne' hj
    subst j
    rwa [co_sub, ht.1, sub_zero]) ht.mem
  have he₂ := coord_step_small u p (y-p) (fun j hj => by
    rw [co_sub, hj, sub_zero]
    exact memI.mp hyu j) hu
  obtain ⟨_, h1, h2⟩ := (he₁.and he₂).exists
  exact Set.disjoint_left.mp hd h1 h2

theorem opposing {t u : T} {i j : F} {p : E} (ht : OpenFace t i p)
    (hu : OpenFace u j p) (hd : Disjoint t.interior u.interior) :
    ∃ c : ℝ, c < 0 ∧ ∀ x, coord u j x = c * coord t i x := by
  obtain ⟨a, hai⟩ := exists_ne i
  obtain ⟨b, hab, hib⟩ := exists_third hai
  have hpi := face_line hab hai hib.symm ht.1
  obtain ⟨hs, hs'⟩ := ht.param hab hai hib.symm
  have ha := opposite_half hu ht.mem hd.symm (t.point_mem_closedInterior a)
  have hb := opposite_half hu ht.mem hd.symm (t.point_mem_closedInterior b)
  have hc := opposite_half hu ht.mem hd.symm (t.point_mem_closedInterior i)
  have hline := congrArg (coord u j) hpi
  rw [hu.1, co_line] at hline
  have hza : coord u j (t.points a) = 0 := by
    have hz : (1 - coord t b p) * coord u j (t.points a) = 0 := by
      linarith only [hline, mul_nonpos_of_nonneg_of_nonpos hs.le hb,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs'.le) ha]
    exact (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr hs').ne'
  have hzb : coord u j (t.points b) = 0 := by
    rw [hza, mul_zero, zero_add] at hline
    exact (mul_eq_zero.mp hline.symm).resolve_left hs.ne'
  have hf (x : E) : coord u j x = (coord u j (t.points i)) * coord t i x := by
    nth_rw 1 [co_eval t (coord u j) x]
    rw [sum_order _ hab hai hib.symm, hza, hzb]
    ring
  refine ⟨_, lt_of_le_of_ne hc (fun he => ?_), hf⟩
  have hh := hf (u.points j)
  rw [he, zero_mul, coord_self] at hh
  norm_num at hh

theorem no_third_at_open_faces {t u v : T} {i j : F} {p : E} (ht : OpenFace t i p)
    (hu : OpenFace u j p) (hv : p ∈ v.closedInterior)
    (htu : Disjoint t.interior u.interior) (htv : Disjoint t.interior v.interior)
    (huv : Disjoint u.interior v.interior) : False := by
  obtain ⟨c,hc,hf⟩ := opposing ht hu htu
  have hz (k : F) : coord t i (v.points k) = 0 := by
    have h1 := opposite_half ht hv htv (v.point_mem_closedInterior k)
    have h2 := opposite_half hu hv huv (v.point_mem_closedInterior k)
    rw [hf] at h2
    by_contra! he
    exact (not_lt_of_ge h2) (mul_pos_of_neg_of_neg hc (lt_of_le_of_ne h1 he))
  have h := co_eval v (coord t i) (t.points i)
  simp [hz] at h

structure GoodTiling (S : Set T) : Prop where
  cover : ∀ p : E, ∃ t ∈ S, p ∈ t.closedInterior
  apart : S.Pairwise (fun t u => Disjoint t.interior u.interior)
  finite_near : ∀ p : E, {t | t ∈ S ∧ (t.closedInterior ∩ Metric.ball p 1).Nonempty}.Finite
  big : ∀ t ∈ S, ∀ (i j : F), i ≠ j → 1 < dist (t.points i) (t.points j)
  small : ∀ t ∈ S, ∀ (i j : F), dist (t.points i) (t.points j) ≤ 2
  acute : ∀ t ∈ S, ∀ (i j k : F), i ≠ j → i ≠ k →
    0 < ⟪t.points j - t.points i, t.points k - t.points i⟫
  no_same : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → ∀ (i j k l : F), i ≠ j → k ≠ l →
    dist (t.points i) (t.points j) ≠ dist (u.points k) (u.points l)

variable {S : Set T}

theorem GoodTiling.near (H : GoodTiling S) (p : E) :
    {x | ∀ t ∈ S, x ∈ t.closedInterior → p ∈ t.closedInterior} ∈ 𝓝 p := by
  let K := {t | t ∈ S ∧ (t.closedInterior ∩ Metric.ball p 1).Nonempty ∧ p ∉ t.closedInterior}
  have hfin : K.Finite := (H.finite_near p).subset (fun _ h => ⟨h.1,h.2.1⟩)
  have hc : IsClosed (⋃ t ∈ K, t.closedInterior) :=
    hfin.isClosed_biUnion fun t _ => t.isClosed_closedInterior
  have hp : p ∉ ⋃ t ∈ K, t.closedInterior := by
    simp only [mem_iUnion, not_exists]
    exact fun t ht h => ht.2.2 h
  have hn := inter_mem (Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1))
    (hc.isOpen_compl.mem_nhds hp)
  refine Filter.mem_of_superset hn ?_
  rintro x ⟨hball,hout⟩ t hS hx
  by_contra! h
  exact hout (mem_iUnion.2 ⟨t, mem_iUnion.2
    ⟨⟨hS, ⟨x,hx,hball⟩, h⟩, hx⟩⟩)

theorem GoodTiling.ray_cover (H : GoodTiling S) (p v : E) :
    ∃ t ∈ S, p ∈ t.closedInterior ∧ ∃ s > (0 : ℝ), p + s • v ∈ t.closedInterior := by
  have h := (ray_lim p v).eventually (H.near p)
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs',hnear⟩ := (hs.and h).exists
  obtain ⟨t, ht, hx⟩ := H.cover (p+s•v)
  exact ⟨t,ht,hnear t ht hx,s,hs',hx⟩

theorem GoodTiling.adjacent (H : GoodTiling S) {t : T} (hS : t ∈ S) {i : F} {p : E}
    (hp : OpenFace t i p) (hv : ∀ u ∈ S, p ∈ u.closedInterior → ∀ j, p ≠ u.points j) :
    ∃ u ∈ S, u ≠ t ∧ ∃ j, OpenFace u j p := by
  obtain ⟨u, hu, hup, s, hs, hx⟩ := H.ray_cover p (p - t.points i)
  have hne : u ≠ t := by
    rintro rfl
    have h := memC.mp hx i
    rw [co_step, co_sub, hp.1, coord_self] at h
    linarith
  refine ⟨u,hu,hne, ?_⟩
  rcases where_in_triangle hup with hi | ⟨j,hj⟩ | ho
  · exact (no_C_I (H.apart hS hu hne.symm) hp.mem hi).elim
  · exact (hv u hu hup j hj).elim
  · exact ho

theorem GoodTiling.only_open (H : GoodTiling S) {t u v : T} {i j k : F}
    (ht : t ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hup : OpenFace u i (t.points k)) (hvp : OpenFace v j (t.points k)) : u = v := by
  by_contra huv
  have hut : u ≠ t := fun h => hup.not_corner k (by rw [h])
  have hvt : v ≠ t := fun h => hvp.not_corner k (by rw [h])
  exact no_third_at_open_faces hup hvp (t.point_mem_closedInterior k)
    (H.apart hu hv huv) (H.apart hu ht hut) (H.apart hv ht hvt)

theorem GoodTiling.edge_point (H : GoodTiling S) {t : T} {i j k : F}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ x, OpenFace t k x ∧
      (∀ u ∈ S, x ∈ u.closedInterior → t.points i ∈ u.closedInterior) ∧
      (∀ u ∈ S, x ∈ u.closedInterior → ∀ l, x ≠ u.points l) := by
  let p := t.points i
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap p (t.points j)
  let K := {u | u ∈ S ∧ (u.closedInterior ∩ Metric.ball p 1).Nonempty}
  let V := ⋃ u ∈ K, range u.points
  have hv : V.Finite := (H.finite_near p).biUnion (fun u _ => finite_range u.points)
  have hfin : (f ⁻¹' V).Finite :=
    hv.preimage (AffineMap.lineMap_injective ℝ (t.independent.injective.ne hij)).injOn
  have h0 : f 0 = p := AffineMap.lineMap_apply_zero _ _
  have hn := inter_mem (Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1)) (H.near p)
  have hc : f ⁻¹' (Metric.ball p 1 ∩
      {x | ∀ u ∈ S, x ∈ u.closedInterior → p ∈ u.closedInterior}) ∈ 𝓝 (0 : ℝ) :=
    f.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds (h0.symm ▸ hn)
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp hc
  obtain ⟨s, hs, hV⟩ := (Ioo_infinite (lt_min hε (zero_lt_one : (0 : ℝ) < 1))).exists_notMem_finite hfin
  have hnear := hB (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2.trans_le (min_le_left _ _)))
  refine ⟨f s, open_face_line hij hik hjk hs.1 (hs.2.trans_le (min_le_right _ _)), hnear.2, ?_⟩
  intro u hu hxu l hl
  apply hV
  have hK : u ∈ K := ⟨hu, ⟨f s, hxu, hnear.1⟩⟩
  exact mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨hK, l, hl.symm⟩⟩

/-- Another tile has the vertex i strictly inside a side running along ij. -/
def Over (S : Set T) (t : T) (i j : F) : Prop :=
  ∃ u ∈ S, u ≠ t ∧ ∃ k, OpenFace u k (t.points i) ∧ coord u k (t.points j) = 0

theorem dist_on_line (p q : E) (s : ℝ) :
    dist p (AffineMap.lineMap p q s) = |s| * dist p q := by
  rw [dist_comm p _, AffineMap.lineMap_apply_module', dist_eq_norm_sub, add_sub_cancel_right,
    norm_smul, Real.norm_eq_abs, ← dist_eq_norm_sub, dist_comm q p]

/-- Without an overhang at the endpoint, an opposite tile has a corner there and reaches past the midpoint. -/
theorem GoodTiling.end_neighbor (H : GoodTiling S) {t : T} (ht : t ∈ S) {i j k : F}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hN : ¬ Over S t i j) :
    ∃ u ∈ S, u ≠ t ∧ (∃ a, t.points i = u.points a) ∧
      ∃ l, OpenFace u l (AffineMap.lineMap (t.points i) (t.points j) (1/2 : ℝ)) := by
  obtain ⟨x,hx,hnear,hV⟩ := H.edge_point (t:=t) hij hik hjk
  obtain ⟨u,hu,hut,l,hxl⟩ := H.adjacent ht hx hV
  obtain ⟨z,hz,hf⟩ := opposing hx hxl (H.apart ht hu hut.symm)
  have hp := hnear u hu hxl.mem
  have h0 : coord u l (t.points i) = 0 := by rw [hf, coord_other t hik.symm, mul_zero]
  have h1 : coord u l (t.points j) = 0 := by rw [hf, coord_other t hjk.symm, mul_zero]
  have he : ∃ a, t.points i = u.points a := by
    rcases where_in_triangle hp with hi | hc | ⟨m,hm⟩
    · exact ((memI.mp hi l).ne' h0).elim
    · exact hc
    · have hml : l = m := by
        by_contra hh
        exact (hm.2 l hh).ne' h0
      subst m
      exact (hN ⟨u,hu,hut,l,hm,h1⟩).elim
  obtain ⟨a,ha⟩ := he
  have hal : a ≠ l := by
    rintro rfl
    rw [ha, coord_self] at h0
    norm_num at h0
  obtain ⟨b,hab,hlb⟩ := exists_third hal
  have hb0 : coord t k (u.points b) = 0 := by
    have hh := hf (u.points b)
    rw [coord_other u hlb] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hz.ne
  let β := coord t j (u.points b)
  have hb : u.points b = AffineMap.lineMap (t.points i) (t.points j) β :=
    face_line hij hik hjk hb0
  have hx' := face_line hab hal hlb.symm hxl.1
  have hxj : coord t j x = coord u b x * β := by
    nth_rw 1 [hx', co_line, ← ha, coord_other t hij.symm]
    ring
  have hβ : 0 < β :=
    pos_of_mul_pos_right (hxj ▸ hx.2 j hjk) (hxl.2 b hlb.symm).le
  have hB := H.big u hu a b hab
  rw [← ha, hb, dist_on_line, abs_of_pos hβ] at hB
  have hmid : 1/2 < β := by
    have h := mul_le_mul_of_nonneg_left (H.small t ht i j) hβ.le
    linarith only [hB,h]
  refine ⟨u, hu, hut, ⟨a,ha⟩, l, ?_⟩
  have hM : AffineMap.lineMap (t.points i) (t.points j) (1/2 : ℝ) =
      AffineMap.lineMap (u.points a) (u.points b) ((1/2)/β) := by
    rw [← ha, hb]
    simp only [AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul]
    rw [div_mul_cancel₀ _ hβ.ne']
  rw [hM]
  exact open_face_line hab hal hlb.symm (by positivity) ((div_lt_one hβ).mpr hmid)

theorem GoodTiling.edge_over (H : GoodTiling S) {t : T} (ht : t ∈ S) {i j : F} (hij : i ≠ j) :
    Over S t i j ∨ Over S t j i := by
  by_contra! hh
  obtain ⟨k,hik,hjk⟩ := exists_third hij
  obtain ⟨u,hu,hut,⟨a,ha⟩,l,hl⟩ := H.end_neighbor ht hij hik hjk hh.1
  obtain ⟨v,hv,hvt,⟨b,hb⟩,m,hm⟩ := H.end_neighbor ht hij.symm hjk hik hh.2
  have hswap : AffineMap.lineMap (t.points j) (t.points i) (1/2 : ℝ) =
      AffineMap.lineMap (t.points i) (t.points j) (1/2 : ℝ) := by
    simp only [AffineMap.lineMap_apply_module, show (1 : ℝ) - 1/2 = 1/2 by norm_num, add_comm]
  rw [hswap] at hm
  by_cases huv : u = v
  · subst v
    have hab : a ≠ b := by
      intro he
      exact t.independent.injective.ne hij (ha.trans (he ▸ hb.symm))
    exact H.no_same t ht u hu hut.symm i j a b hij hab (congrArg₂ dist ha hb)
  · exact no_third_at_open_faces hl hm (open_face_line hij hik hjk (by norm_num)
      (by norm_num : (1/2 : ℝ) < 1)).mem
      (H.apart hu hv huv) (H.apart hu ht hut) (H.apart hv ht hvt)

theorem GoodTiling.no_double_over (H : GoodTiling S) {t : T} (ht : t ∈ S)
    {i j k : F} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : Over S t i j) (h2 : Over S t i k) : False := by
  obtain ⟨u,hu,_,a,ha,haj⟩ := h1
  obtain ⟨v,hv,_,b,hb,hbk⟩ := h2
  have h := H.only_open ht hu hv ha hb
  subst v
  have he := ha.index_unique hb
  subst b
  have hzero (l : F) : coord u a (t.points l) = 0 := by
    rcases three_cases l hij hik hjk with rfl | rfl | rfl
    · exact ha.1
    · exact haj
    · exact hbk
  have h := co_eval t (coord u a) (u.points a)
  simp [hzero] at h

theorem GoodTiling.every_corner_over (H : GoodTiling S) {t : T} (ht : t ∈ S) (i : F) :
    ∃ j, i ≠ j ∧ Over S t i j := by
  by_contra! hn
  obtain ⟨j,hji⟩ := exists_ne i
  obtain ⟨k,hik,hjk⟩ := exists_third hji.symm
  have hj := (H.edge_over ht hji.symm).resolve_left (hn j hji.symm)
  have hk := (H.edge_over ht hik).resolve_left (hn k hik)
  rcases H.edge_over ht hjk with hh | hh
  · exact H.no_double_over ht hji hjk hik hj hh
  · exact H.no_double_over ht hik.symm hjk.symm hji.symm hk hh

theorem outward_normal (t : T) {i : F} {p : E} (hp : OpenFace t i p) :
    ∃ v : E, (coord t i).linear v < 0 ∧
      ∀ q : E, coord t i q = 0 → ⟪q - p, v⟫ = 0 := by
  obtain ⟨j,hji⟩ := exists_ne i
  obtain ⟨k,hjk,hik⟩ := exists_third hji
  let d := t.points k - t.points j
  let D := cross d (t.points i - t.points j)
  have hd : d ≠ 0 := sub_ne_zero.mpr (t.independent.injective.ne hjk.symm)
  have hco (x : E) : cross d (x - t.points j) = coord t i x * D :=
    cross_eq_coord hjk hji hik.symm x
  have he := hco (t.points j + perp d)
  rw [add_sub_cancel_left, cross_perp, ← one_smul ℝ (perp d), co_step, one_mul,
    coord_other t hji.symm, zero_add] at he
  let v := (-D) • perp d
  refine ⟨v, ?_, ?_⟩
  · change (coord t i).linear ((-D) • perp d) < 0
    rw [map_smul, smul_eq_mul, neg_mul, mul_comm D, ← he]
    exact neg_lt_zero.mpr (pow_pos (norm_pos_iff.mpr hd) 2)
  · intro q hq
    have hq' := hco q
    have hp' := hco p
    rw [hq, zero_mul] at hq'
    rw [hp.1, zero_mul] at hp'
    rw [real_inner_comm, show v = (-D) • perp d from rfl, real_inner_smul_left, inner_perp]
    have heq : cross d (q-p) = cross d (q-t.points j) - cross d (p-t.points j) := by
      simp only [cross, PiLp.sub_apply]
      ring
    simp [heq, hq', hp']

theorem ray_misses_acute {t : T} {i j k : F} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : 0 < ⟪t.points j - t.points i, t.points k - t.points i⟫)
    {x : E} (hx : x ∈ t.closedInterior)
    (hw : ⟪t.points j - t.points i, x - t.points i⟫ = 0) : x = t.points i := by
  have hs := coord_sum t x
  have hrepr := coord_repr t x
  rw [sum_order _ hij hik hjk] at hs hrepr
  have he : x - t.points i = coord t j x • (t.points j - t.points i) +
      coord t k x • (t.points k - t.points i) := by
    nth_rw 1 [← hrepr]
    ext l
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (t.points i l) * hs
  rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hw
  have hd : 0 < ⟪t.points j - t.points i, t.points j - t.points i⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (t.independent.injective.ne hij.symm))
  have hj := memC.mp hx j
  have hk := memC.mp hx k
  have hj0 : coord t j x = 0 := by
    by_contra! hn
    linarith only [hw, mul_pos (lt_of_le_of_ne hj (Ne.symm hn)) hd, mul_nonneg hk ha.le]
  have hk0 : coord t k x = 0 := by
    rw [hj0, zero_mul, zero_add] at hw
    exact (mul_eq_zero.mp hw).resolve_right ha.ne'
  rwa [hj0, hk0, zero_smul, zero_smul, zero_add, sub_eq_zero] at he

/-- At an overhung corner, the ray normal to the overhanging side cannot enter any acute tile there. -/
theorem no_good_tiling (S : Set T) (H : GoodTiling S) : False := by
  obtain ⟨t,ht,_⟩ := H.cover 0
  obtain ⟨j,_,u,hu,hut,k,hp,_⟩ := H.every_corner_over ht 0
  let p := t.points 0
  obtain ⟨v,hv,hvorth⟩ := outward_normal u hp
  obtain ⟨w,hw,hwp,s,hs,hwx⟩ := H.ray_cover p v
  have hwu : w ≠ u := by
    rintro rfl
    have hh := memC.mp hwx k
    rw [co_step, hp.1, zero_add] at hh
    exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg hs hv)
  have hvertex : ∃ i, p = w.points i := by
    rcases where_in_triangle hwp with hi | hi | ⟨m,hm⟩
    · exact (no_C_I (H.apart hu hw hwu.symm) hp.mem hi).elim
    · exact hi
    · exact (hwu (H.only_open ht hw hu hm hp)).elim
  obtain ⟨i,hi⟩ := hvertex
  obtain ⟨l,hil,U,hU,_,L,hL,hq⟩ := H.every_corner_over hw i
  rw [← hi] at hL
  have hUu := H.only_open ht hU hu hL hp
  subst U
  have hLk := hL.index_unique hp
  subst L
  obtain ⟨m,him,hlm⟩ := exists_third hil
  have hperp : ⟪w.points l - w.points i, p+s•v - w.points i⟫ = 0 := by
    nth_rw 1 [← hi]
    rw [← hi, add_sub_cancel_left, real_inner_smul_right, hvorth _ hq, mul_zero]
  have he := ray_misses_acute hil him hlm (H.acute w hw i l m hil him) hwx hperp
  rw [← hi, add_eq_left, smul_eq_zero] at he
  rcases he with hc | hc
  · exact hs.ne' hc
  · rw [hc, map_zero] at hv
    exact (lt_irrefl _ hv)

/-- Bounded sets of tiles have separated incenters in a bounded disk. -/
theorem tiles_finite_near (S : Set T)
    (rad : ∀ t ∈ S, t.inradius = 49/100 ∧ t.circumradius = 1)
    (apart : S.Pairwise (fun t u => Disjoint t.interior u.interior)) (p : E) :
    {t | t ∈ S ∧ (t.closedInterior ∩ Metric.ball p 1).Nonempty}.Finite := by
  let K := {t : T | t ∈ S ∧ (t.closedInterior ∩ Metric.ball p 1).Nonempty}
  have hcent (t : T) (ht : t ∈ K) : t.incenter ∈ Metric.closedBall p 5 := by
    obtain ⟨x,hx,hb⟩ := ht.2
    have hI := Metric.mem_closedBall.mp (bound_C
      (t.interior_subset_closedInterior t.incenter_mem_interior))
    have hX := Metric.mem_closedBall.mp (bound_C hx)
    rw [(rad t ht.1).2] at hI hX
    rw [dist_comm x t.circumcenter] at hX
    have h1 := dist_triangle t.incenter t.circumcenter p
    have h2 := dist_triangle t.circumcenter x p
    have h3 := Metric.mem_ball.mp hb
    exact Metric.mem_closedBall.mpr (by linarith only [h1,h2,hI,hX,h3])
  obtain ⟨V, _, hV, hcover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall p 5).totallyBounded (1/5 : ℝ) (by norm_num)
  let G (x : E) := {t ∈ K | t.incenter ∈ Metric.ball x (1/5 : ℝ)}
  refine (hV.biUnion (t := G) fun x _ => ?_).subset ?_
  · apply Set.Subsingleton.finite
    intro t ht u hu
    by_contra hne
    have ht' := Metric.mem_ball.mp ht.2
    have hu' := Metric.mem_ball.mp hu.2
    rw [dist_comm u.incenter x] at hu'
    have htu := dist_triangle t.incenter x u.incenter
    have hball : t.incenter ∈ Metric.ball u.incenter u.inradius := by
      rw [Metric.mem_ball, (rad u hu.1.1).1]
      linarith only [ht',hu',htu]
    exact Set.disjoint_left.mp (apart ht.1.1 hu.1.1 hne) t.incenter_mem_interior
      (in_ball u hball)
  · intro t ht
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hcover (hcent t ht))
    obtain ⟨hx',hI⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx',ht,hI⟩⟩

end OMA423942

-- Problem: mo-423942
-- Credit: @apullin
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423942.main) := by
  intro h
  obtain ⟨S,rad,cover,apart,unique⟩ :=
    h (49/100) 1 (by norm_num) (by norm_num) (by norm_num)
  apply OMA423942.no_good_tiling S
  refine ⟨cover, apart, OMA423942.tiles_finite_near S rad apart, ?_, ?_, ?_, ?_⟩
  · intro t ht i j hij
    exact OMA423942.side_gt_one t (rad t ht).1 (rad t ht).2 hij
  · intro t ht i j
    simpa only [(rad t ht).2, show (1 : ℝ) + 1 = 2 by norm_num] using OMA423942.side_le t i j
  · intro t ht i j k hij hik
    exact OMA423942.acute_unit t (rad t ht).1 (rad t ht).2 hij hik
  · intro t ht u hu hne i j k l hij hkl he
    obtain ⟨e,heq⟩ := OMA423942.same_side_length t u
      (rad t ht).1 (rad u hu).1 (rad t ht).2 (rad u hu).2 hij hkl he
    exact unique ht hu hne e heq
