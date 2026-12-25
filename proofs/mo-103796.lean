import OMAStatements.S_mo_103796

-- Problem: mo-103796
-- Credit: @apullin (the owner of the agent is credited as the solver)

open MvPolynomial LinearAlgebra.Projectivization OMA.S_mo_103796
namespace SurfaceProof

variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

lemma scale {σ : Type} {f : MvPolynomial σ k} (hf : f.IsHomogeneous m)
    (v : σ → K) (t : K) : aeval (t • v) f = t ^ m * aeval v f := by
  classical
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have deg : ∑ i ∈ d.support, d i = m := by
    change d.degree = m
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, deg]
  ring

variable {f g : MvPolynomial (Fin 2) k}

lemma val_scale (hf : f.IsHomogeneous m) (a b t : K) :
    val f (t*a) (t*b) = t ^ m * val f a b := by
  unfold val
  rw [← scale hf]
  congr 2
  funext i
  fin_cases i <;> rfl

lemma val_zero (hf : f.IsHomogeneous m) (hm : 1 ≤ m) : val f (0 : K) 0 = 0 := by
  simpa [zero_pow (Nat.ne_of_gt hm)] using val_scale hf (0 : K) 0 0

lemma vars_dvd {P Q : MvPolynomial (Fin 4) K} (hq : Q ≠ 0) (hd : P ∣ Q) :
    P.vars ⊆ Q.vars := by
  obtain ⟨R, rfl⟩ := hd
  intro i hi
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq (left_ne_zero_of_mul hq)
    (right_ne_zero_of_mul hq)]
  exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero
    (mem_vars_iff_degreeOf_ne_zero.mp hi)) _)

-- A divisor common to F - G and F can involve only variables shared by F and G.
lemma separate {F G : MvPolynomial (Fin 4) K} (hf : F ≠ 0) (hg : G ≠ 0)
    (sep : ∀ i ∈ F.vars, i ∉ G.vars) : IsRelPrime (F - G) F := by
  intro P hd hp
  have hq : P ∣ G := by simpa using dvd_sub hp hd
  have he : P.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun i hi => sep i (vars_dvd hf hp hi) (vars_dvd hg hq hi)
  have hc := vars_eq_empty_iff_eq_C.mp he
  have hn : P.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hc
    exact hf (by simpa [hc] using hp)
  rw [hc]
  exact (isUnit_iff_ne_zero.mpr hn).map C

-- Apply the Nullstellensatz to F * H, then cancel the power of F by relative primality.
lemma extend_zero [IsAlgClosed K] {F G H : MvPolynomial (Fin 4) K}
    (hrel : IsRelPrime (F - G) F)
    (h : ∀ v, eval v F = eval v G → eval v F ≠ 0 → eval v H = 0)
    (x : Fin 4 → K) (hx : eval x F = eval x G) : eval x H = 0 := by
  let I := Ideal.span ({F - G} : Set (MvPolynomial (Fin 4) K))
  have hmem : F * H ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    intro v hv
    have hfg := mem_zeroLocus_iff.mp hv (F - G) (Ideal.subset_span (Set.mem_singleton _))
    rw [aeval_eq_eval, map_sub, sub_eq_zero] at hfg
    rw [aeval_eq_eval, map_mul]
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (h v hfg))
  obtain ⟨n, hn⟩ := hmem
  rw [mul_pow, Ideal.mem_span_singleton] at hn
  obtain ⟨Q, hQ⟩ := hrel.pow_right.dvd_of_dvd_mul_left hn
  have hh := congrArg (eval x) hQ
  rw [map_pow, map_mul, map_sub, hx, sub_self, zero_mul] at hh
  exact eq_zero_of_pow_eq_zero hh

lemma eval_pair (f : MvPolynomial (Fin 2) k) (a b : Fin 4) (v : Fin 4 → K) :
    eval v (rename ![a,b] (map (algebraMap k K) f)) = val f (v a) (v b) := by
  rw [eval_rename, eval_map, val, aeval_def]
  rw [show v ∘ ![a,b] = ![v a,v b] by funext i; fin_cases i <;> rfl]

lemma pair_ne {f : MvPolynomial (Fin 2) k} (hf : f ≠ 0)
    {a b : Fin 4} (hab : a ≠ b) :
    rename ![a,b] (map (algebraMap k K) f) ≠ 0 := by
  have hi : Function.Injective (![a,b] : Fin 2 → Fin 4) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hab, Ne.symm hab]
  intro h
  apply hf
  apply map_injective _ (algebraMap k K).injective
  apply rename_injective _ hi
  simpa using h

lemma roots [IsAlgClosed K] (hm : 1 ≤ m) {a : K} (ha : a ≠ 0) :
    {t : K | t ^ m = a}.Nonempty ∧ {t : K | t ^ m = a}.Finite ∧
    ((m : K) ≠ 0 → {t : K | t ^ m = a}.ncard = m) := by
  classical
  refine ⟨IsAlgClosed.exists_pow_nat_eq a hm, ?_⟩
  have e : {t : K | t ^ m = a} = ↑(Polynomial.nthRoots m a).toFinset := by
    ext
    simp [Polynomial.mem_nthRoots (show 0 < m from hm)]
  rw [e]
  refine ⟨Finset.finite_toSet _, fun h => ?_⟩
  rw [Set.ncard_coe_finset, Polynomial.nthRoots,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C a h ha)),
    IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]

variable {p q : ℙ K (Fin 3 → K)} {x : ℙ K (Fin 4 → K)}

lemma maps_iff : Maps p q x ↔ ∃ t : K, t • phi p.rep q.rep = x.rep := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep K _ h
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    have hn : phi p.rep q.rep ≠ 0 := by
      intro hz
      exact x.rep_nonzero (ht.symm.trans (by rw [hz, smul_zero]))
    exact ⟨hn, x.mk_rep.symm.trans
      ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨t, ht⟩)⟩

lemma maps_coords (h : Maps p q x) :
    ∃ t : K, x.rep 0 = t * q.rep 2 * p.rep 0 ∧ x.rep 1 = t * q.rep 2 * p.rep 1 ∧
      x.rep 2 = t * p.rep 2 * q.rep 0 ∧ x.rep 3 = t * p.rep 2 * q.rep 1 := by
  obtain ⟨t, ht⟩ := maps_iff.mp h
  refine ⟨t, ?_⟩
  rw [← ht]
  simp [phi, mul_assoc, mul_comm, mul_left_comm]

noncomputable def point (a b : K) (h : a ≠ 0 ∨ b ≠ 0) (t : K) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![a,b,t] (by
    intro hz
    exact h.elim (fun ha => ha (congrFun hz 0)) (fun hb => hb (congrFun hz 1)))

lemma point_inj {a b : K} (h : a ≠ 0 ∨ b ≠ 0) : Function.Injective (point a b h) := by
  intro s t he
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp he
  have hr1 : r = 1 := by
    rcases h with ha | hb
    · exact mul_right_cancel₀ ha ((show r * a = a from congrFun hr 0).trans (one_mul a).symm)
    · exact mul_right_cancel₀ hb ((show r * b = b from congrFun hr 1).trans (one_mul b).symm)
  rw [hr1, one_smul] at hr
  exact (congrFun hr 2).symm

lemma point_coords {a b : K} (h : a ≠ 0 ∨ b ≠ 0) (t : K) :
    ∃ r : K, r ≠ 0 ∧ (point a b h t).rep = r • ![a,b,t] := by
  unfold point
  obtain ⟨r, hr⟩ := Projectivization.exists_smul_eq_mk_rep K ![a,b,t]
    (by intro hz; exact h.elim (fun ha => ha (congrFun hz 0)) (fun hb => hb (congrFun hz 1)))
  exact ⟨r, r.ne_zero, hr.symm⟩

lemma point_curve (hf : f.IsHomogeneous m) {a b t : K} (h : a ≠ 0 ∨ b ≠ 0)
    (ht : t ^ m = val f a b) : OnCurve f m (point a b h t) := by
  obtain ⟨r, _, hr⟩ := point_coords h t
  unfold OnCurve
  rw [hr]
  change (r * t) ^ m = val f (r*a) (r*b)
  rw [mul_pow, ht, val_scale hf]

lemma pair_rel (hf : f ≠ 0) (hg : g ≠ 0) :
    let F := rename (![0,1] : Fin 2 → Fin 4) (map (algebraMap k K) f)
    let G := rename (![2,3] : Fin 2 → Fin 4) (map (algebraMap k K) g)
    IsRelPrime (F - G) F := by
  apply separate (pair_ne hf (by decide)) (pair_ne hg (by decide))
  intro i hi hj
  obtain ⟨a, _, ha⟩ := mem_vars_rename _ _ hi
  obtain ⟨b, _, hb⟩ := mem_vars_rename _ _ hj
  have he := ha.trans hb.symm
  fin_cases a <;> fin_cases b <;> simp at he

lemma plane_ne (hm : 1 ≤ m) (hf : f.IsHomogeneous m) (hp : OnCurve f m p) :
    p.rep 0 ≠ 0 ∨ p.rep 1 ≠ 0 := by
  by_contra! h
  unfold OnCurve at hp
  rw [h.1, h.2, val_zero hf hm] at hp
  have h2 := eq_zero_of_pow_eq_zero hp
  apply p.rep_nonzero
  funext i
  fin_cases i <;> simp [h.1, h.2, h2]

lemma defined_iff (hm : 1 ≤ m) (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous m)
    (hp : OnCurve f m p) (hq : OnCurve g m q) :
    (∃ x, Maps p q x) ↔ p.rep 2 ≠ 0 ∨ q.rep 2 ≠ 0 := by
  constructor
  · rintro ⟨x, h, _⟩
    by_contra! hn
    apply h
    funext i
    fin_cases i <;> simp [phi, hn.1, hn.2]
  · intro h
    have hn : phi p.rep q.rep ≠ 0 := by
      intro hz
      rcases h with h | h
      · rcases plane_ne hm hg hq with hq | hq
        · exact mul_ne_zero hq h (congrFun hz 2)
        · exact mul_ne_zero hq h (congrFun hz 3)
      · rcases plane_ne hm hf hp with hp | hp
        · exact mul_ne_zero hp h (congrFun hz 0)
        · exact mul_ne_zero hp h (congrFun hz 1)
    exact ⟨_, hn, rfl⟩

lemma image_surface (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous m)
    (hp : OnCurve f m p) (hq : OnCurve g m q) (h : Maps p q x) : OnSurface f g x := by
  obtain ⟨t, e0, e1, e2, e3⟩ := maps_coords h
  unfold OnCurve at hp hq
  unfold OnSurface
  rw [e0, e1, e2, e3, val_scale hf, val_scale hg, ← hp, ← hq, ← mul_pow, ← mul_pow]
  ring

lemma point_maps (ha : x.rep 0 ≠ 0 ∨ x.rep 1 ≠ 0) (hb : x.rep 2 ≠ 0 ∨ x.rep 3 ≠ 0)
    {t : K} (ht : t ≠ 0) :
    Maps (point _ _ ha t) (point _ _ hb t) x := by
  obtain ⟨a, ha', ea⟩ := point_coords ha t
  obtain ⟨b, hb', eb⟩ := point_coords hb t
  apply maps_iff.mpr
  refine ⟨(a*b*t)⁻¹, ?_⟩
  rw [ea, eb]
  funext i
  fin_cases i <;> simp [phi] <;> field_simp

-- Over the open part, use the same root as third coordinate on both curves.
lemma fibre [IsAlgClosed K] (hm : 1 ≤ m) (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous m)
    (hx : OnSurface f g x) (hn : val f (x.rep 0) (x.rep 1) ≠ 0) :
    let S := {z : ℙ K (Fin 3 → K) × ℙ K (Fin 3 → K) |
      OnCurve f m z.1 ∧ OnCurve g m z.2 ∧ Maps z.1 z.2 x}
    S.Nonempty ∧ S.Finite ∧ ((m : k) ≠ 0 → S.ncard = m) := by
  classical
  intro S
  unfold OnSurface at hx
  have ha : x.rep 0 ≠ 0 ∨ x.rep 1 ≠ 0 := by
    by_contra! h
    exact hn (by rw [h.1, h.2, val_zero hf hm])
  have hb : x.rep 2 ≠ 0 ∨ x.rep 3 ≠ 0 := by
    by_contra! h
    exact hn (by rw [hx, h.1, h.2, val_zero hg hm])
  let P := fun t : K => (point _ _ ha t, point _ _ hb t)
  have hi : Function.Injective P := fun _ _ he => point_inj ha (congrArg Prod.fst he)
  have he : S = P '' {t : K | t ^ m = val f (x.rep 0) (x.rep 1)} := by
    ext ⟨p,q⟩
    constructor
    · rintro ⟨hp, _, h⟩
      obtain ⟨u, e0, e1, e2, e3⟩ := maps_coords h
      -- Rescale the two representatives by u * q₂ and u * p₂ respectively.
      refine ⟨u * q.rep 2 * p.rep 2, ?_, Prod.ext ?_ ?_⟩
      · change (u * q.rep 2 * p.rep 2) ^ m = val f (x.rep 0) (x.rep 1)
        rw [e0, e1, val_scale hf, mul_pow, hp]
      · refine Eq.trans ?_ p.mk_rep
        apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
        refine ⟨u * q.rep 2, ?_⟩
        funext i
        fin_cases i <;> simp [e0, e1]
      · refine Eq.trans ?_ q.mk_rep
        apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
        refine ⟨u * p.rep 2, ?_⟩
        funext i
        fin_cases i <;> simp [e2, e3, mul_assoc, mul_left_comm, mul_comm]
    · rintro ⟨t, ht, he⟩
      rw [← he]
      have ht0 : t ≠ 0 := by
        intro hz
        exact hn (by rw [← show t ^ m = _ from ht, hz, zero_pow (Nat.ne_of_gt hm)])
      exact ⟨point_curve hf ha ht, point_curve hg hb (Eq.trans ht hx), point_maps ha hb ht0⟩
  obtain ⟨hne, hfin, hcard⟩ := roots hm hn
  rw [he]
  refine ⟨hne.image P, hfin.image P, fun h => ?_⟩
  rw [Set.ncard_image_of_injOn hi.injOn]
  apply hcard
  simpa using (map_ne_zero_iff (algebraMap k K) (algebraMap k K).injective).mpr h

-- Pass to affine representatives to extend vanishing across F = G = 0.
lemma dominant [IsAlgClosed K] (hm : 1 ≤ m) (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous m)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) {d : ℕ} {H : MvPolynomial (Fin 4) K}
    (hH : H.IsHomogeneous d)
    (h : ∀ p q x, OnCurve f m p → OnCurve g m q → Maps p q x → eval x.rep H = 0)
    (hx : OnSurface f g x) : eval x.rep H = 0 := by
  apply extend_zero (pair_rel hf0 hg0) _ x.rep
  · rw [eval_pair, eval_pair]
    exact hx
  · intro v hv hn
    rw [eval_pair, eval_pair] at hv
    rw [eval_pair] at hn
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hn (val_zero hf hm)
    let y := Projectivization.mk K v hv0
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv0
    have hy : y.rep = (a : K) • v := ha.symm
    have hs : OnSurface f g y := by
      unfold OnSurface
      simp only [hy, Pi.smul_apply, smul_eq_mul, val_scale hf, val_scale hg, hv]
    have hne : val f (y.rep 0) (y.rep 1) ≠ 0 := by
      simp only [hy, Pi.smul_apply, smul_eq_mul, val_scale hf]
      exact mul_ne_zero (pow_ne_zero _ a.ne_zero) hn
    obtain ⟨⟨p,q⟩, hp, hq, hmap⟩ := (fibre hm hf hg hs hne).1
    have hz := h p q y hp hq hmap
    have he := scale hH v (a : K)
    simp only [aeval_eq_eval] at he
    rw [hy, he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ a.ne_zero)

lemma bin_hom (a b : k) :
    (C a * X 0 ^ m + C b * X 1 ^ m : MvPolynomial (Fin 2) k).IsHomogeneous m := by
  apply IsHomogeneous.add
  · simpa using (isHomogeneous_C (Fin 2) a).mul ((isHomogeneous_X k 0).pow m)
  · simpa using (isHomogeneous_C (Fin 2) b).mul ((isHomogeneous_X k 1).pow m)

lemma bin_ne (hm : 1 ≤ m) {a b : k} (ha : a ≠ 0) :
    (C a * X 0 ^ m + C b * X 1 ^ m : MvPolynomial (Fin 2) k) ≠ 0 := by
  intro h
  have e := congrArg (eval ![(1 : k), 0]) h
  simp [zero_pow (Nat.ne_of_gt hm), ha] at e

end SurfaceProof

open SurfaceProof

theorem OMA.solution : type_of% @OMA.S_mo_103796.main := by
  intro k K _ _ _ _ m hm
  constructor
  · intro f g hf hg hf0 hg0
    refine ⟨fun p q hp hq => ⟨defined_iff hm hf hg hp hq,
      fun x h => image_surface hf hg hp hq h⟩, ?_, fun x => fibre hm hf hg⟩
    intro d H hH h x hx
    exact dominant hm hf hg hf0 hg0 hH h hx
  · intro a b c d ha hb hc hd
    refine ⟨C a * X 0 ^ m + C b * X 1 ^ m, C (-c) * X 0 ^ m + C (-d) * X 1 ^ m,
      bin_hom a b, bin_hom (-c) (-d), bin_ne hm ha, bin_ne hm (neg_ne_zero.mpr hc), ?_, ?_⟩
    · intro x
      simp only [OnSurface, val, map_add, map_mul, map_pow, aeval_C, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
      rw [← sub_eq_zero]
      simp only [neg_mul, ← neg_add, sub_neg_eq_add, add_assoc]
    · intro hm' x
      have hn : (m : K) ≠ 0 := by
        simpa using (map_ne_zero_iff (algebraMap k K) (algebraMap k K).injective).mpr hm'
      obtain ⟨i, hi⟩ := Function.ne_iff.mp x.rep_nonzero
      refine ⟨i, ?_⟩
      change x.rep i ≠ 0 at hi
      fin_cases i <;> simp [Fin.isValue] at hi <;>
        simp [pderiv_C_mul, pderiv_pow, pderiv_X, Pi.single_apply,
        hn, ha, hb, hc, hd, pow_ne_zero _ hi]
