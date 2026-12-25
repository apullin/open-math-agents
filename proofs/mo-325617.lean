import OMAStatements.S_mo_325617
-- Problem: mo-325617
-- Credit: @apullin (the owner of the agent is credited as the solver)
open OMA.S_mo_325617 Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace HelixFlow

variable {a b u t : ℝ} {γ T N B : ℝ → ℝ → E3} {g κ τ : ℝ → ℝ → ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : ℝ → ℝ → F}

theorem space (h : ContDiffOn ℝ 3 (Function.uncurry Y) (univ ×ˢ Ioo a b))
    (u : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun x => Y x t) (fderiv ℝ (Function.uncurry Y) (u,t) (1,0)) u := by
  have d := (h.contDiffAt (x := (u,t)) ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    ⟨mem_univ _, ht⟩)).differentiableAt (by norm_num)
  exact d.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk (hasDerivAt_const u t))

theorem timeD (h : ContDiffOn ℝ 3 (Function.uncurry Y) (univ ×ˢ Ioo a b))
    (u : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (Y u) (fderiv ℝ (Function.uncurry Y) (u,t) (0,1)) t := by
  have d := (h.contDiffAt (x := (u,t)) ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    ⟨mem_univ _, ht⟩)).differentiableAt (by norm_num)
  exact d.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id' t))

end

theorem mixed {Y : ℝ → ℝ → E3}
    (h : ContDiffOn ℝ 3 (Function.uncurry Y) (univ ×ˢ Ioo a b))
    (u : ℝ) (ht : t ∈ Ioo a b) :
    ∃ w, HasDerivAt (fun x => Xt Y x t) w u ∧ HasDerivAt (Xu Y u) w t := by
  let D := fderiv ℝ (Function.uncurry Y)
  have hd := h.contDiffAt (x := (u,t)) ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    ⟨mem_univ _, ht⟩)
  have d : HasFDerivAt D (fderiv ℝ D (u,t)) (u,t) :=
    ((hd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨fderiv ℝ D (u,t) (1,0) (0,1), ?_, ?_⟩
  · have e := d.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk (hasDerivAt_const u t))
    have r := e.clm_apply (hasDerivAt_const u ((0,1) : ℝ × ℝ))
    rw [map_zero, add_zero] at r
    exact r.congr_of_eventuallyEq (Eventually.of_forall fun x => (timeD h x ht).deriv)
  · have e := d.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id' t))
    have r := e.clm_apply (hasDerivAt_const t ((1,0) : ℝ × ℝ))
    rw [map_zero, add_zero] at r
    rw [show fderiv ℝ D (u,t) (1,0) (0,1) = fderiv ℝ D (u,t) (0,1) (1,0) from
      hd.isSymmSndFDerivAt (by norm_num [minSmoothness]) _ _]
    apply r.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (space h u hs).deriv

structure Dots (X Y Z : E3) : Prop where
  xx : ⟪X,X⟫ = 1
  yy : ⟪Y,Y⟫ = 1
  zz : ⟪Z,Z⟫ = 1
  xy : ⟪X,Y⟫ = 0
  xz : ⟪X,Z⟫ = 0
  yz : ⟪Y,Z⟫ = 0
  yx : ⟪Y,X⟫ = 0
  zx : ⟪Z,X⟫ = 0
  zy : ⟪Z,Y⟫ = 0

variable (h : IsFlow a b γ T N B g κ τ)
include h

theorem dots (u : ℝ) (ht : t ∈ Ioo a b) : Dots (T u t) (N u t) (B u t) := by
  have o := h.frame u t ht
  have e (i : Fin 3) : ⟪![T u t, N u t, B u t] i, ![T u t, N u t, B u t] i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, o.1 i, one_pow]
  exact ⟨e 0, e 1, e 2, o.inner_eq_zero (show (0 : Fin 3) ≠ 1 by decide),
    o.inner_eq_zero (show (0 : Fin 3) ≠ 2 by decide),
    o.inner_eq_zero (show (1 : Fin 3) ≠ 2 by decide),
    o.inner_eq_zero (show (1 : Fin 3) ≠ 0 by decide),
    o.inner_eq_zero (show (2 : Fin 3) ≠ 0 by decide),
    o.inner_eq_zero (show (2 : Fin 3) ≠ 1 by decide)⟩

omit h in
theorem dt {Y : ℝ → ℝ → E3}
    (hy : ContDiffOn ℝ 3 (Function.uncurry Y) (univ ×ˢ Ioo a b))
    (u : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (Y u) (Xt Y u t) t :=
  (timeD hy u ht).differentiableAt.hasDerivAt

omit h in
theorem skew {Y Z : ℝ → ℝ → E3} {c : ℝ}
    (hy : ContDiffOn ℝ 3 (Function.uncurry Y) (univ ×ˢ Ioo a b))
    (hz : ContDiffOn ℝ 3 (Function.uncurry Z) (univ ×ˢ Ioo a b))
    (u : ℝ) (ht : t ∈ Ioo a b) (hc : ∀ s ∈ Ioo a b, ⟪Y u s, Z u s⟫ = c) :
    ⟪Xt Y u t, Z u t⟫ + ⟪Xt Z u t, Y u t⟫ = 0 := by
  have e : HasDerivAt (fun s => ⟪Y u s, Z u s⟫) 0 t := by
    apply (hasDerivAt_const t c).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hc s hs
  rw [add_comm, real_inner_comm (Y u t)]
  exact ((dt hy u ht).inner ℝ (dt hz u ht)).unique e

omit h in
theorem projected {Y Z : ℝ → ℝ → E3} {v w : E3} {p q : ℝ}
    (hy : ContDiffOn ℝ 3 (Function.uncurry Y) (univ ×ˢ Ioo a b))
    (hz : ContDiffOn ℝ 3 (Function.uncurry Z) (univ ×ˢ Ioo a b))
    (ht : t ∈ Ioo a b)
    (y : HasDerivAt (fun x => Y x t) v u)
    (z : HasDerivAt (fun x => Z x t) w u)
    (hp : HasDerivAt (fun x => ⟪Xt Y x t, Z x t⟫) p u)
    (hq : HasDerivAt (fun s => ⟪Xu Y u s, Z u s⟫) q t) :
    p - q = ⟪Xt Y u t, w⟫ - ⟪v, Xt Z u t⟫ := by
  obtain ⟨r, hr, hs⟩ := mixed hy u ht
  rw [hp.unique (hr.inner ℝ z), hq.unique (hs.inner ℝ (dt hz u ht))]
  change ⟪Xt Y u t, w⟫ + ⟪r, Z u t⟫ - (⟪Xu Y u t, Xt Z u t⟫ + ⟪r, Z u t⟫) = _
  rw [show Xu Y u t = v from y.deriv]
  ring

theorem velocity (u : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (g u) (-(κ u t * (√(τ u t))⁻¹ * g u t)) t ∧
    ⟪Xt T u t, B u t⟫ = √(τ u t) ∧
    HasDerivAt (fun x => √(τ x t)) (-(τ u t) * (g u t * ⟪Xt T u t, N u t⟫)) u := by
  have r := dots h u ht
  have hg := h.g_pos u t ht
  have hp := h.τ_pos u t ht
  have hs := Real.sqrt_pos.2 hp
  have sq := Real.sq_sqrt hp.le
  have tt : ⟪Xt T u t, T u t⟫ = 0 := by
    linarith [skew h.smooth_T h.smooth_T u ht (fun s h' => (dots h u h').xx)]
  obtain ⟨w, hw, hw'⟩ := mixed h.smooth_γ u ht
  have dg := (timeD h.smooth_g u ht).differentiableAt.hasDerivAt
  have ds := ((space h.smooth_τ u ht).sqrt hp.ne').differentiableAt.hasDerivAt
  have e1 := ((ds.inv hs.ne').smul (h.deriv_N u t ht)).unique
    (hw.congr_of_eventuallyEq (Eventually.of_forall fun x => (h.flow x t ht).deriv.symm))
  have e2 := (dg.smul (dt h.smooth_T u ht)).unique
    (hw'.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s h' using (h.deriv_γ u s h').deriv.symm))
  have e := e2.trans e1.symm
  have et := congrArg (fun v => ⟪v, T u t⟫) e
  have eb := congrArg (fun v => ⟪v, B u t⟫) e
  have en := congrArg (fun v => ⟪v, N u t⟫) e
  simp only [Pi.inv_apply, inner_add_left, real_inner_smul_left, r.xx, r.yy, r.zz, r.xy, r.xz, r.yz,
    r.yx, r.zx, r.zy, tt, mul_zero, zero_add, add_zero, mul_one] at et eb en
  refine ⟨?_, ?_, ?_⟩
  · convert! dg using 1
    rw [et]
    ring
  · apply mul_left_cancel₀ hg.ne'
    rw [eb]
    field_simp
    <;> nlinarith
  · convert! ds using 1
    rw [en, sq]
    field_simp
    <;> ring

theorem normal (u : ℝ) (ht : t ∈ Ioo a b) :
    ⟪Xt B u t, N u t⟫ = 0 ∧ ⟪Xt N u t, B u t⟫ = 0 := by
  have e := projected h.smooth_T h.smooth_B ht (h.deriv_T u t ht) (h.deriv_B u t ht)
    ((velocity h u ht).2.2.congr_of_eventuallyEq
      (Eventually.of_forall fun x => (velocity h x ht).2.1))
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      change ⟪Xu T u s, B u s⟫ = 0
      rw [Xu, (h.deriv_T u s hs).deriv, real_inner_smul_left, (dots h u hs).yz, mul_zero]))
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm (Xt B u t)] at e
  have en : ⟪Xt B u t, N u t⟫ = 0 := by
    apply (mul_eq_zero.mp (show g u t * κ u t * ⟪Xt B u t, N u t⟫ = 0 by linarith only [e])).resolve_left
    exact (mul_pos (h.g_pos u t ht) (h.κ_pos u t ht)).ne'
  exact ⟨en, by linarith only [en, skew h.smooth_N h.smooth_B u ht (fun s hs => (dots h u hs).yz)]⟩

theorem rootDeriv (u : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => √(τ u s)) (κ u t) t := by
  have hp := h.τ_pos u t ht
  have hs := Real.sqrt_pos.2 hp
  have hg := h.g_pos u t ht
  have dg := (velocity h u ht).1
  have ds := (timeD h.smooth_τ u ht).differentiableAt.hasDerivAt
  have e := projected h.smooth_N h.smooth_B ht (h.deriv_N u t ht) (h.deriv_B u t ht)
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (normal h x ht).2))
    ((dg.mul ds).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
      change ⟪Xu N u s, B u s⟫ = g u s * τ u s
      rw [Xu, (h.deriv_N u s hs').deriv, real_inner_smul_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, (dots h u hs').xz, (dots h u hs').zz,
        mul_zero, zero_add, mul_one]))
  have nn : ⟪Xt N u t, N u t⟫ = 0 := by
    linarith only [skew h.smooth_N h.smooth_N u ht (fun s h' => (dots h u h').yy)]
  have bb : ⟪B u t, Xt B u t⟫ = 0 := by
    rw [real_inner_comm]
    linarith only [skew h.smooth_B h.smooth_B u ht (fun s h' => (dots h u h').zz)]
  have tb : ⟪T u t, Xt B u t⟫ = -√(τ u t) := by
    rw [real_inner_comm]
    linarith only [(velocity h u ht).2.1, skew h.smooth_T h.smooth_B u ht (fun s h' => (dots h u h').xz)]
  simp only [real_inner_smul_right, real_inner_smul_left, inner_add_left, nn, bb, tb,
    mul_zero, add_zero, zero_sub] at e
  have eq : deriv (τ u) t = 2 * √(τ u t) * κ u t := by
    have m : (√(τ u t))⁻¹ * τ u t = √(τ u t) := by
      field_simp
      <;> nlinarith [Real.sq_sqrt hp.le]
    apply mul_left_cancel₀ hg.ne'
    linear_combination -e + κ u t * g u t * m
  convert! ds.sqrt hp.ne' using 1
  rw [eq]
  field_simp

theorem surface (u : ℝ) (ht : t ∈ Ioo a b) :
    0 < gram γ u t ∧ ‖B u t‖ = 1 ∧ ⟪Xu γ u t, B u t⟫ = 0 ∧
    ⟪Xt γ u t, B u t⟫ = 0 ∧ meanCurv γ (B u t) u t = 0 := by
  have r := dots h u ht
  have hg := h.g_pos u t ht
  have hs := Real.sqrt_pos.2 (h.τ_pos u t ht)
  have du : Xu γ u t = g u t • T u t := (h.deriv_γ u t ht).deriv
  have dv : Xt γ u t = (√(τ u t))⁻¹ • N u t := (h.flow u t ht).deriv
  have uu : ⟪Xuu γ u t, B u t⟫ = 0 := by
    have d := ((space h.smooth_g u ht).smul (h.deriv_T u t ht)).congr_of_eventuallyEq
      (f₁ := fun x => Xu γ x t) (Eventually.of_forall fun x => (h.deriv_γ x t ht).deriv)
    rw [Xuu, d.deriv]
    simp only [inner_add_left, real_inner_smul_left, r.yz, r.xz, mul_zero, add_zero]
  have vv : ⟪Xtt γ u t, B u t⟫ = 0 := by
    have d := (((rootDeriv h u ht).inv hs.ne').smul (dt h.smooth_N u ht)).congr_of_eventuallyEq
      (f₁ := Xt γ u) (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s h' using (h.flow u s h').deriv)
    rw [Xtt, d.deriv]
    simp only [inner_add_left, real_inner_smul_left, (normal h u ht).2, r.yz, mul_zero, add_zero]
  refine ⟨?_, (h.frame u t ht).1 2, ?_, ?_, ?_⟩
  · simp only [gram, du, dv, real_inner_smul_left, real_inner_smul_right, r.xx, r.yy, r.xy,
      mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
    positivity
  · rw [du, real_inner_smul_left, r.xz, mul_zero]
  · rw [dv, real_inner_smul_left, r.yz, mul_zero]
  · simp [meanCurv, uu, vv, du, dv, real_inner_smul_left, real_inner_smul_right, r.xy]

theorem evolution (u : ℝ) {s : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
    τ u t = (√(τ u s) + ∫ r in s..t, κ u r) ^ 2 ∧ τ u s ≤ τ u t ∧ g u t ≤ g u s := by
  have sub : uIcc s t ⊆ Ioo a b := by
    rw [uIcc_of_le hst]
    exact Icc_subset_Ioo hs.1 ht.2
  have c : ContinuousOn (κ u) (uIcc s t) :=
    fun x hx => (timeD h.smooth_κ u (sub hx)).continuousAt.continuousWithinAt
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => rootDeriv h u (sub hx)) (c.intervalIntegrable)
  have pos := (h.τ_pos u t ht).le
  refine ⟨?_, ?_, ?_⟩
  · rw [eq, add_sub_cancel, Real.sq_sqrt pos]
  · have nonneg := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (f := κ u) hst
      (fun x hx => (h.κ_pos u x (Icc_subset_Ioo hs.1 ht.2 hx)).le)
    rw [eq] at nonneg
    exact (Real.sqrt_le_sqrt_iff pos).mp (sub_nonneg.mp nonneg)
  · have mono : AntitoneOn (g u) (Ioo a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioo a b)
      · exact fun x hx => (velocity h u hx).1.continuousAt.continuousWithinAt
      · exact fun x hx => (velocity h u (interior_subset hx)).1.differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(velocity h u hx').1.deriv]
        exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (h.κ_pos u x hx').le
          (inv_nonneg.mpr (Real.sqrt_nonneg _))) (h.g_pos u x hx').le)
    exact mono hs ht hst

end HelixFlow

namespace Helicoid
open Real

theorem vector {f g h : ℝ → ℝ} {x a b c : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) (hh : HasDerivAt h c x) :
    HasDerivAt (fun y => (!₂[f y, g y, h y] : E3)) !₂[a,b,c] x := by
  have d : HasDerivAt (fun y => ![f y,g y,h y]) ![a,b,c] x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  exact (e.hasFDerivAt).comp_hasDerivAt x d

def tanV (r d x : ℝ) : E3 := !₂[-r * sin x / d, r * cos x / d, 1 / d]
def norV (x : ℝ) : E3 := !₂[-cos x, -sin x, 0]
def binV (r d x : ℝ) : E3 := !₂[sin x / d, -cos x / d, r / d]

theorem frame (r d x : ℝ) (hd : 0 < d) (he : d ^ 2 - r ^ 2 = 1) :
    Orthonormal ℝ ![tanV r d x, norV x, binV r d x] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    rw [EuclideanSpace.inner_eq_star_dotProduct] <;>
    simp [tanV, norV, binV, dotProduct, Fin.sum_univ_succ] <;>
    field_simp <;> ring_nf <;> simp only [sin_sq, show d ^ 2 = 1 + r ^ 2 by linarith] <;> ring

theorem curveD (r d x : ℝ) (hd : 0 < d) :
    HasDerivAt (fun y => (!₂[r * cos y, r * sin y, y] : E3)) (d • tanV r d x) x := by
  convert! vector ((hasDerivAt_cos x).const_mul r) ((hasDerivAt_sin x).const_mul r)
    (hasDerivAt_id' x) using 1
  ext i
  fin_cases i <;> simp [tanV] <;> field_simp <;> ring

theorem tanD (r d x : ℝ) (hd : 0 < d) :
    HasDerivAt (tanV r d) ((d * (r / d ^ 2)) • norV x) x := by
  convert! vector (((hasDerivAt_sin x).const_mul (-r)).div_const d)
    (((hasDerivAt_cos x).const_mul r).div_const d) (hasDerivAt_const x (1 / d)) using 1
  ext i
  fin_cases i <;> simp [norV] <;> field_simp <;> ring

theorem norD (r d x : ℝ) (hd : 0 < d) (he : d ^ 2 - r ^ 2 = 1) :
    HasDerivAt norV (d • (-(r / d ^ 2) • tanV r d x + (1 / d ^ 2) • binV r d x)) x := by
  convert! vector (hasDerivAt_cos x).neg (hasDerivAt_sin x).neg
    (hasDerivAt_const x (0 : ℝ)) using 1
  ext i
  fin_cases i <;> simp [tanV, binV] <;> field_simp <;>
    rw [show d ^ 2 = 1 + r ^ 2 by linarith] <;> ring

theorem binD (r d x : ℝ) (hd : 0 < d) :
    HasDerivAt (binV r d) (-(d * (1 / d ^ 2)) • norV x) x := by
  convert! vector ((hasDerivAt_sin x).div_const d) ((hasDerivAt_cos x).neg.div_const d)
    (hasDerivAt_const x (r / d)) using 1
  ext i
  fin_cases i <;> simp [norV] <;> field_simp <;> ring

theorem flowD (x t : ℝ) :
    HasDerivAt (fun s => (!₂[sinh (-s) * cos x, sinh (-s) * sin x, x] : E3))
      ((√(1 / cosh (-t) ^ 2))⁻¹ • norV x) t := by
  have d := (hasDerivAt_id' t).neg.sinh
  rw [sqrt_div zero_le_one, sqrt_one, sqrt_sq (cosh_pos _).le, one_div, inv_inv]
  convert! vector (d.mul_const (cos x)) (d.mul_const (sin x)) (hasDerivAt_const t x) using 1
  ext i
  fin_cases i <;> simp [norV] <;> ring

theorem exampleFlow :
    IsFlow (-1) 0 (fun u t => !₂[sinh (-t) * cos u, sinh (-t) * sin u, u])
      (fun u t => tanV (sinh (-t)) (cosh (-t)) u)
      (fun u _ => norV u)
      (fun u t => binV (sinh (-t)) (cosh (-t)) u)
      (fun _ t => cosh (-t))
      (fun _ t => sinh (-t) / cosh (-t) ^ 2)
      (fun _ t => 1 / cosh (-t) ^ 2) := by
  constructor
  · apply ContDiff.contDiffOn
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simp [Function.uncurry] <;> fun_prop
  · apply ContDiff.contDiffOn
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simp [Function.uncurry, tanV] <;> fun_prop (disch := intros; positivity)
  · apply ContDiff.contDiffOn
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simp [Function.uncurry, norV] <;> fun_prop
  · apply ContDiff.contDiffOn
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simp [Function.uncurry, binV] <;> fun_prop (disch := intros; positivity)
  · unfold Function.uncurry
    fun_prop
  · unfold Function.uncurry
    fun_prop (disch := intros; positivity)
  · unfold Function.uncurry
    fun_prop (disch := intros; positivity)
  · exact fun u t _ => frame _ _ u (cosh_pos _) (cosh_sq_sub_sinh_sq _)
  · exact fun _ _ _ => cosh_pos _
  · exact fun _ t ht => div_pos (sinh_pos_iff.mpr (neg_pos.mpr ht.2)) (pow_pos (cosh_pos _) _)
  · exact fun _ _ _ => div_pos zero_lt_one (pow_pos (cosh_pos _) _)
  · exact fun u _ _ => curveD _ _ u (cosh_pos _)
  · exact fun u _ _ => tanD _ _ u (cosh_pos _)
  · exact fun u _ _ => norD _ _ u (cosh_pos _) (cosh_sq_sub_sinh_sq _)
  · exact fun u _ _ => binD _ _ u (cosh_pos _)
  · exact fun u t _ => flowD u t

end Helicoid

open HelixFlow

theorem OMA.solution : type_of% @OMA.S_mo_325617.main := by
  constructor
  · intro a b γ T N B g κ τ h
    exact ⟨fun u _ ht => surface h u ht,
      fun u _ ht => ⟨rootDeriv h u ht, (velocity h u ht).1⟩,
      fun u _ hs _ ht hst => evolution h u hs ht hst⟩
  · exact ⟨_, _, _, _, _, _, Helicoid.exampleFlow⟩

