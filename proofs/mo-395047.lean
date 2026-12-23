import OMAStatements.S_mo_395047

-- Problem: mo-395047
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_395047 Polynomial Filter Topology
open scoped Classical
noncomputable section
namespace Cusp

lemma const_of_unit (p : ℂ[X]) (hp : ∀ s : ℂ, p.eval s ≠ 0) :
    p = C (p.coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  by_contra h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p (degree_ne_of_natDegree_ne h)
  exact hp x hx

lemma proportional (p q : ℂ[X]) (hp : p.eval 0 ≠ 0)
    (h : ∀ s : ℂ, ∃ r t : ℂ[X], r.eval s ≠ 0 ∧ t.eval s ≠ 0 ∧ p*t = q*r) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ s : ℂ, p.eval s = k * q.eval s := by
  obtain ⟨a,b,ha,hb,hab⟩ := extract_gcd p q
  generalize gcd p q = d at ha hb
  have hg : d ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at ha
    simp [ha] at hp
  have hc : IsRelPrime a b := fun _ hx hy => isUnit_of_dvd_unit (dvd_gcd hx hy) hab
  have hn : ∀ s : ℂ, a.eval s ≠ 0 ∧ b.eval s ≠ 0 := by
    intro s
    obtain ⟨r,t,hr,ht,he⟩ := h s
    rw [ha,hb,mul_assoc d a,mul_assoc d b] at he
    have e := congrArg (eval s) (mul_left_cancel₀ hg he)
    simp only [eval_mul] at e
    have ho : a.eval s ≠ 0 ∨ b.eval s ≠ 0 :=
      (hc.isCoprime.map (evalRingHom s)).ne_zero_or_ne_zero
    rcases ho with h1 | h2
    · exact ⟨h1, left_ne_zero_of_mul (e ▸ mul_ne_zero h1 ht : b.eval s * r.eval s ≠ 0)⟩
    · exact ⟨left_ne_zero_of_mul (e.symm ▸ mul_ne_zero h2 hr : a.eval s * t.eval s ≠ 0), h2⟩
  have h0 := hn 0
  rw [const_of_unit a (fun s => (hn s).1)] at ha h0
  rw [const_of_unit b (fun s => (hn s).2)] at hb h0
  simp only [eval_C] at h0
  refine ⟨a.coeff 0 / b.coeff 0, div_ne_zero h0.1 h0.2, fun s => ?_⟩
  rw [ha,hb,eval_mul,eval_mul,eval_C,eval_C]
  field_simp [h0.2]

def axis (p : Poly) : ℂ[X] := MvPolynomial.eval₂Hom C ![X,0,0] p

@[simp] lemma eval_axis (p : Poly) (s : ℂ) : (axis p).eval s = val p s 0 0 := by
  induction p using MvPolynomial.induction_on with
  | C => simp [axis,val]
  | add p q hp hq => simp_all [axis,val]
  | mul_X p i hp => fin_cases i <;> simp_all [axis,val]

lemma val_cont (p : Poly) {x y z : ℂ → ℂ}
    (hx : ContinuousAt x 0) (hy : ContinuousAt y 0) (hz : ContinuousAt z 0) :
    ContinuousAt (fun s => val p (x s) (y s) (z s)) 0 := by
  apply (MvPolynomial.continuous_eval p).continuousAt.comp (f := fun s => ![x s,y s,z s])
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

lemma at_zero {f g : ℂ → ℂ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : ∀ᶠ x in 𝓝[≠] (0 : ℂ), f x = g x) : f 0 = g 0 :=
  tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto.mono_left nhdsWithin_le_nhds) (hg.tendsto.mono_left nhdsWithin_le_nhds) he

lemma power_match {f g : ℂ → ℂ} {i j : ℕ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h0 : f 0 ≠ 0) (h1 : g 0 ≠ 0)
    (he : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x^i * f x = x^j * g x) : f 0 = g 0 := by
  have aux : ∀ {p q : ℕ} {a b : ℂ → ℂ}, p ≤ q → ContinuousAt a 0 → ContinuousAt b 0 →
      a 0 ≠ 0 → (∀ᶠ x in 𝓝[≠] (0 : ℂ), x^p * a x = x^q * b x) → a 0 = b 0 := by
    intro p q a b hp ha hb hn h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hp
    have e : a 0 = (0:ℂ)^n * b 0 := by
      apply at_zero ha ((continuousAt_id.pow n).mul hb)
      filter_upwards [h, self_mem_nhdsWithin] with x hx hx0
      rw [pow_add,mul_assoc] at hx
      exact mul_left_cancel₀ (pow_ne_zero p (show x ≠ 0 from hx0)) hx
    cases n with
    | zero => simpa using e
    | succ n => simp [hn] at e
  rcases le_total i j with hij|hji
  · exact aux hij hf hg h0 he
  · exact (aux hji hg hf h1 (he.mono fun _ h => h.symm)).symm

lemma specialize_strict {G : Form} {u : ℂ} (hg : ContinuousAt (G 1 u) 0)
    (hn : G 1 u 0 ≠ 0) (P Q : ℂ → ℂ → ℂ)
    (hc : ∀ t : ℂ → ℂ, ContinuousAt t 0 →
      ContinuousAt (fun v => P v (t v)) 0 ∧ ContinuousAt (fun v => Q v (t v)) 0)
    (he : ∀ v t, v ≠ 0 → strict G u v t = 0 → P v t = Q v t) :
    P 0 0 = Q 0 0 := by
  let t := fun v => -(u*v) / G 1 u v
  obtain ⟨hP,hQ⟩ := hc t (by unfold t; fun_prop)
  have h := at_zero hP hQ (by
    filter_upwards [self_mem_nhdsWithin, (hg.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
      with v hv hv'
    apply he v (t v) hv
    unfold strict t
    rw [div_mul_cancel₀ _ hv',add_neg_cancel])
  simpa [t] using h

lemma edge_eq {G f : Form} {a b m : ℕ} {U E : Fraction}
    (hu : node G f a b U) (he : edgeAt G f b m E) {u : ℂ}
    (hg : ContinuousAt (G 1 u) 0) (hn : G 1 u 0 ≠ 0) :
    (-G 1 u 0)^b * val U.N u 0 0 * (u^a * val E.D u 0 0) =
      (u-2)^m * val U.D u 0 0 * (u^b * val E.N u 0 0) := by
  apply specialize_strict hg hn
    (fun v t => (-G 1 u v)^b * val U.N u v t * (u^a * val E.D u v t))
    (fun v t => (u-2)^m * val U.D u v t * (u^b * val E.N u v t))
  · intro t ht
    have h (p : Poly) := val_cont p (continuousAt_const (y := u)) continuousAt_id ht
    exact ⟨((hg.neg.pow b).mul (h U.N)).mul (continuousAt_const.mul (h E.D)),
      (continuousAt_const.mul (h U.D)).mul (continuousAt_const.mul (h E.N))⟩
  intro v t hv hs
  have hh : t * (-G 1 u v) = u*v := by unfold strict at hs; linear_combination -hs
  apply mul_left_cancel₀ (pow_ne_zero b hv)
  calc
    _ = (-G 1 u v)^b * (u^a * v^b * val U.N u v t) * val E.D u v t := by ring
    _ = (t * (-G 1 u v))^b * (u-2)^m * val E.N u v t * val U.D u v t := by
      rw [← hu.2 u v t hs, mul_assoc (_ ^ b) (f _ _ _ * _), mul_right_comm (f _ _ _),
        he u v t hs, mul_pow]
      ring
    _ = _ := by rw [hh,mul_pow]; ring

lemma vertex_eq {G f : Form} {a b c : ℕ} {U V : Fraction}
    (hu : node G f a b U) (hv : node (rotate G) (rotate f) b c V)
    {x u : ℂ} (hx : x*u = 1)
    (hr : ∀ v, rotate G 1 (v*x) x = x^4 * G 1 u v)
    (hg : ContinuousAt (G 1 u) 0) (hn : G 1 u 0 ≠ 0) :
    val U.N u 0 0 * val V.D 0 x 0 =
      x^(a+b+c) * val V.N 0 x 0 * val U.D u 0 0 := by
  have e := specialize_strict hg hn
    (fun v t => val U.N u v t * val V.D (v*x) x (t*u))
    (fun v t => x^(a+b+c) * val V.N (v*x) x (t*u) * val U.D u v t)
    (by
      intro t ht
      have h (p : Poly) := val_cont p (continuousAt_const (y := u)) continuousAt_id ht
      have k (p : Poly) := val_cont p (continuousAt_id.mul (continuousAt_const (y := x)))
        (continuousAt_const (y := x)) (ht.mul (continuousAt_const (y := u)))
      exact ⟨(h U.N).mul (k V.D), (continuousAt_const.mul (k V.N)).mul (h U.D)⟩)
    (by
      intro v t hne hs
      have hs' : strict (rotate G) (v*x) x (t*u) = 0 := by
        unfold strict
        rw [hr]
        unfold strict at hs
        linear_combination x^3 * hs + (t*x^3*G 1 u v - v*x^2) * hx
      have h := hv.2 _ _ _ hs'
      have htx : t*u*x = t := by rw [mul_assoc,mul_comm u,hx,mul_one]
      have hvx : t*u*(v*x) = t*v := by rw [mul_comm v,←mul_assoc,htx]
      unfold rotate at h
      rw [htx,hvx,mul_pow] at h
      apply mul_left_cancel₀ (pow_ne_zero b hne)
      rw [pow_add,pow_add]
      have hpow : x^a * u^a = 1 := by rw [←mul_pow,hx,one_pow]
      linear_combination -x^a * val V.D (v*x) x (t*u) * hu.2 u v t hs +
        x^a * val U.D u v t * h - v^b * val U.N u v t * val V.D (v*x) x (t*u) *
          hpow)
  simpa using e

structure Chart (G : Form) (g : ℂ[X]) : Prop where
  axis_eq : ∀ u, g.eval u = G 1 u 0
  one : G 1 0 0 = 1
  next_one : rotate G 1 0 0 = 1
  cont : ∀ u, ContinuousAt (G 1 u) 0
  next_cont : ContinuousAt (fun x => rotate G 1 0 x) 0
  scale : ∀ x u, x*u = 1 → ∀ v, rotate G 1 (v*x) x = x^4 * G 1 u v


lemma edge_const {G f : Form} {g : ℂ[X]} {a b m : ℕ} {U : Fraction}
    (H : Chart G g) (hu : node G f a b U) (he : edge G f b m) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ u : ℂ, (-G 1 u 0)^b * val U.N u 0 0 =
      k * ((u-2)^m * val U.D u 0 0) := by
  let p := (-g)^b * axis U.N
  let q := (X - C 2)^m * axis U.D
  have hp : p.eval 0 ≠ 0 := by
    simp [p,H.axis_eq,H.one,hu.1.1]
  have hq : q.eval 0 ≠ 0 := by
    simp [q,hu.1.2]
  suffices ∃ k : ℂ, k ≠ 0 ∧ ∀ u : ℂ, p.eval u = k * q.eval u by
    simpa only [p,q,eval_mul,eval_pow,eval_neg,eval_axis,H.axis_eq,eval_sub,eval_X,eval_C] using this
  apply proportional p q hp
  intro s
  by_cases hs : s = 0
  · subst s
    exact ⟨p,q,hp,hq,mul_comm p q⟩
  obtain ⟨E,hE,hE'⟩ := he s hs
  refine ⟨X^b * axis E.N, X^a * axis E.D, ?_, ?_, ?_⟩
  · simp [hs,hE.1]
  · simp [hs,hE.2]
  have hgn : g ≠ 0 := by
    intro hz
    have h := H.axis_eq 0
    simp [hz,H.one] at h
  apply eq_of_infinite_eval_eq
  intro hfin
  obtain ⟨u,h1,h2⟩ := ((eventually_cofinite_not_isRoot hgn).and
    (show ∀ᶠ u in cofinite, u ∉ _ from hfin.compl_mem_cofinite)).exists
  apply h2
  rw [IsRoot.def,H.axis_eq] at h1
  simp only [Set.mem_setOf_eq,p,q,eval_mul,eval_pow,eval_neg,eval_axis,H.axis_eq,eval_sub,eval_X,eval_C]
  exact edge_eq hu hE' (H.cont u) h1

lemma near_eq {G f : Form} {g : ℂ[X]} {a b c m : ℕ} {U V : Fraction} {k : ℂ}
    (H : Chart G g) (hu : node G f a b U) (hv : node (rotate G) (rotate f) b c V)
    (hk : ∀ u : ℂ, (-G 1 u 0)^b * val U.N u 0 0 = k * ((u-2)^m * val U.D u 0 0)) :
    ∀ᶠ x in 𝓝[≠] (0 : ℂ), x^(a+b+c+m) * ((-rotate G 1 0 x)^b * val V.N 0 x 0) =
      x^(4*b) * (k * (1-2*x)^m * val V.D 0 x 0) := by
  have hd : axis U.D ≠ 0 := by
    intro h
    have hh := eval_axis U.D 0
    exact hu.1.2 (by rw [← hh,h,eval_zero])
  have hR : rotate G 1 0 0 ≠ 0 := by rw [H.next_one]; exact one_ne_zero
  have hd' : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ¬ (axis U.D).IsRoot x⁻¹ :=
    (((inv_injective.tendsto_cofinite).mono_left (nhdsNE_le_cofinite 0)).eventually
      (eventually_cofinite_not_isRoot hd))
  filter_upwards [self_mem_nhdsWithin,hd',
    (H.next_cont.eventually_ne hR).filter_mono nhdsWithin_le_nhds] with x hx hD hG
  change x ≠ 0 at hx
  rw [IsRoot.def,eval_axis] at hD
  have hr := H.scale x x⁻¹ (mul_inv_cancel₀ hx)
  have hrev := hr 0
  rw [zero_mul] at hrev
  have hgn : G 1 x⁻¹ 0 ≠ 0 := fun h => hG (by rw [hrev,h,mul_zero])
  have he := vertex_eq hu hv (mul_inv_cancel₀ hx) hr (H.cont _) hgn
  have ht : 1-2*x = x*(x⁻¹-2) := by rw [mul_sub,mul_inv_cancel₀ hx,mul_comm x]
  apply mul_right_cancel₀ hD
  rw [hrev,← mul_neg,mul_pow,←pow_mul,ht,mul_pow,pow_add (n := m)]
  linear_combination -x^m*x^(4*b)*(-G 1 x⁻¹ 0)^b * he +
    x^m*x^(4*b)*val V.D 0 x 0 * hk x⁻¹

def ratio (U : Fraction) := val U.N 0 0 0 / val U.D 0 0 0

lemma step {G f : Form} {g : ℂ[X]} {a b c m : ℕ} {U V : Fraction}
    (H : Chart G g) (hu : node G f a b U) (hv : node (rotate G) (rotate f) b c V)
    (he : edge G f b m) : ratio U = (-2)^m * ratio V := by
  obtain ⟨k,hk,h⟩ := edge_const H hu he
  have h1 := h 0
  rw [H.one, zero_sub] at h1
  have h2 : (-rotate G 1 0 0)^b * val V.N 0 0 0 =
      k * (1-2*0)^m * val V.D 0 0 0 := by
    have hc (p : Poly) := val_cont p (continuousAt_const (y := 0))
      (continuousAt_id (x := (0 : ℂ))) (continuousAt_const (y := 0))
    apply power_match (i := a+b+c+m) (j := 4*b)
      ((H.next_cont.neg.pow b).mul (hc V.N))
      ((continuousAt_const (y := k) |>.mul
        ((continuousAt_const (y := (1 : ℂ)) |>.sub
          ((continuousAt_const (y := (2 : ℂ))).mul continuousAt_id)).pow m)).mul (hc V.D))
    · simp [H.next_one,hv.1.1]
    · simp [hk,hv.1.2]
    · exact near_eq H hu hv h
  rw [H.next_one,mul_zero,sub_zero,one_pow,mul_one] at h2
  unfold ratio
  field_simp [hu.1.2,hv.1.2]
  apply mul_left_cancel₀ (show (-1 : ℂ)^b ≠ 0 by simp)
  linear_combination val V.D 0 0 0 * h1 - (-2)^m * val U.D 0 0 0 * h2

lemma no_cartier {G : Form} {g h i : ℂ[X]}
    (H : Chart G g) (I : Chart (rotate G) h) (J : Chart (rotate (rotate G)) i)
    (m : ℕ) (hm : 0 < m) : ¬ cartierMultiple G m := by
  rintro ⟨p,a,b,c,U,V,W,hu,eu,hv,ev,hw,ew⟩
  have h1 := step H hu hv eu
  have h2 := step I hv hw ev
  have h3 := step J hw hu ew
  simp only [pow_zero, one_mul] at h2 h3
  rw [h2,h3] at h1
  have hn : ratio U ≠ 0 := div_ne_zero hu.1.1 hu.1.2
  have he : (1:ℂ) = (-2)^m := mul_right_cancel₀ hn (by simpa only [one_mul] using h1)
  have hr := congrArg norm he
  simp at hr
  exact (ne_of_lt (one_lt_pow₀ (show (1:ℝ) < 2 by norm_num) hm.ne')) hr

abbrev Q := quartic (-(17:ℂ)/4)

lemma first : Chart Q (1 + X^4 + C (-(17:ℂ)/4)*X^2) := by
  constructor
  · intro u; simp [Q,quartic]
  · norm_num [Q,quartic]
  · norm_num [rotate,Q,quartic]
  · intro u; unfold Q quartic; fun_prop
  · unfold rotate Q quartic; fun_prop
  · intro x u h v
    obtain rfl : u = x⁻¹ := (inv_eq_of_mul_eq_one_right h).symm
    have hn : x ≠ 0 := left_ne_zero_of_mul (by rw [h]; exact one_ne_zero)
    unfold rotate Q quartic
    field_simp

lemma second : Chart (rotate Q) (1 + X^4) := by
  constructor
  · intro u; simp [rotate,Q,quartic]
  · norm_num [rotate,Q,quartic]
  · norm_num [rotate,Q,quartic]
  · intro u; unfold rotate Q quartic; fun_prop
  · unfold rotate Q quartic; fun_prop
  · intro x u h v
    obtain rfl : u = x⁻¹ := (inv_eq_of_mul_eq_one_right h).symm
    have hn : x ≠ 0 := left_ne_zero_of_mul (by rw [h]; exact one_ne_zero)
    unfold rotate Q quartic
    field_simp

lemma third : Chart (rotate (rotate Q)) (1 + X^4) := by
  constructor
  · intro u; simp [rotate,Q,quartic,add_comm]
  · norm_num [rotate,Q,quartic]
  · norm_num [rotate,Q,quartic]
  · intro u; unfold rotate Q quartic; fun_prop
  · unfold rotate Q quartic; fun_prop
  · intro x u h v
    obtain rfl : u = x⁻¹ := (inv_eq_of_mul_eq_one_right h).symm
    have hn : x ≠ 0 := left_ne_zero_of_mul (by rw [h]; exact one_ne_zero)
    unfold rotate Q quartic
    field_simp

lemma triangle {G : Form} (h : ∀ u v t, equation G t (t*u) (t*v) = t^3 * strict G u v t)
    (ho : G 1 0 0 = 1) : triangleChart G := by
  refine ⟨h, ?_, ?_, by rw [ho]; exact one_ne_zero, ?_⟩
  · intro u v t
    simp [Matrix.det_fin_three, sq]
  · intro u v
    simp [strict]
  · rintro u v ⟨_,hx,hy,ht⟩
    simp [strict] at hx hy
    subst u
    subst v
    simp [strict,ho] at ht

lemma grad (x y z : ℂ) : singular (equation Q) x y z ↔
    equation Q x y z = 0 ∧
    y*z + 4*x^3 - 17/2*x*y^2 = 0 ∧
    x*z + 4*y^3 - 17/2*x^2*y = 0 ∧
    x*y + 4*z^3 = 0 := by
  unfold singular
  simp (disch := fun_prop) [equation,Q,quartic,deriv_fun_add,deriv_fun_mul,deriv_fun_pow]
  ring_nf
  simp

lemma isolated (x y z : ℂ) :
    singular (equation Q) x y z ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [grad]
  constructor
  · rintro ⟨he,hx,hy,hz⟩
    unfold equation Q quartic at he
    have hp : x*y*z = 0 := by
      linear_combination 4*he - x*hx - y*hy - z*hz
    have z0 : z = 0 := by
      have : z^4 = 0 := by linear_combination (z*hz - hp) / 4
      simpa using this
    subst z
    simp at hz
    rcases hz with hx0|hy0
    · subst x
      simp at hy
      simp [hy]
    · subst y
      simp at hx
      simp [hx]
  · rintro ⟨rfl,rfl,rfl⟩
    simp [equation,Q,quartic]

lemma selfmeet (i : Fin 3) : meet (basisLine i) i = -3 := by
  simp [meet,basisLine]

lemma can (i : Fin 3) : canonical i = 1 := by
  norm_num [canonical,selfmeet]

lemma ell : ellipticTriangle := by
  have h (i : Fin 3) : meet reduced i = -1 := by norm_num [meet,reduced]
  have hn (D : Cycle) (hd : D ≠ 0) : D 0 ≠ 0 ∨ D 1 ≠ 0 ∨ D 2 ≠ 0 := by
    by_contra! hh
    apply hd
    funext i
    fin_cases i <;> simp [hh]
  refine ⟨fun i => by norm_num [selfmeet,h,can], ?_, ?_, by simp [can,h], ?_⟩
  · intro D hd
    simp only [meet,Fin.sum_univ_three]
    have hp : 0 < D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2 := by
      rcases hn D hd with h0|h1|h2
      · nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_pos_of_ne_zero h1]
      · nlinarith [sq_pos_of_ne_zero h2]
    nlinarith [sq_nonneg (D 0-D 1),sq_nonneg (D 0-D 2),sq_nonneg (D 1-D 2)]
  · intro D hd hpos hm i
    have hi := hm i
    simp [meet,Fin.sum_univ_three] at hi
    have h0 : 0 ≤ D 0 := hpos 0
    have h1 : 0 ≤ D 1 := hpos 1
    have h2 : 0 ≤ D 2 := hpos 2
    change 1 ≤ D i
    have := hn D hd
    omega
  · intro D hpos
    simp only [can,meet,Fin.sum_univ_three]
    nlinarith [sq_nonneg (D 0-D 1),sq_nonneg (D 0-D 2),sq_nonneg (D 1-D 2),
      Int.le_self_sq (D 0),Int.le_self_sq (D 1),Int.le_self_sq (D 2)]

end Cusp
end

open Cusp

theorem OMA.solution : type_of% @OMA.S_mo_395047.main := by
  refine ⟨-(17:ℂ)/4, isolated, triangle ?_ Cusp.first.one,
    triangle ?_ second.one, triangle ?_ third.one, ell, ?_, ?_,
    no_cartier Cusp.first second third⟩
  · intro u v t
    unfold equation strict quartic
    ring
  · intro u v t
    unfold equation strict rotate quartic
    ring
  · intro u v t
    unfold equation strict rotate quartic
    ring
  · intro t
    unfold equation quartic
    ring
  · intro v t
    unfold strict quartic
    ring
