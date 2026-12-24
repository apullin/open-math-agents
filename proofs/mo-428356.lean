import OMAStatements.S_mo_428356

-- Problem: mo-428356
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Opposite perturbations as suggested in the statement of mo-428356.
namespace Prism428356

open Set Filter Topology
abbrev XY := ℝ × ℝ
abbrev Pt := XY × ℝ

noncomputable def v : Fin 3 → ℝ × ℝ :=
      fun k =>
        if k = 0 then (0, 1 / Real.sqrt 3)
        else if k = 1 then (-(1 / 2 : ℝ), -(1 / (2 * Real.sqrt 3)))
        else ((1 / 2 : ℝ), -(1 / (2 * Real.sqrt 3)))

noncomputable def e : Fin 3 → Set (ℝ × ℝ) :=
      fun k => segment ℝ (v k) (v (k + 1))

noncomputable def T : Set (ℝ × ℝ) :=
      {x : ℝ × ℝ |
        -x.2 ≤ 1 / (2 * Real.sqrt 3) ∧
        (Real.sqrt 3 / 2) * x.1 + (1 / 2 : ℝ) * x.2 ≤ 1 / (2 * Real.sqrt 3) ∧
        -(Real.sqrt 3 / 2) * x.1 + (1 / 2 : ℝ) * x.2 ≤ 1 / (2 * Real.sqrt 3)}

noncomputable def faces : ℝ → List (Set ((ℝ × ℝ) × ℝ)) := fun H =>
      [ {p | p.1 ∈ T ∧ p.2 = 0},
        {p | p.1 ∈ T ∧ p.2 = H},
        {p | p.1 ∈ e 0 ∧ p.2 ∈ Set.Icc 0 H},
        {p | p.1 ∈ e 1 ∧ p.2 ∈ Set.Icc 0 H},
        {p | p.1 ∈ e 2 ∧ p.2 ∈ Set.Icc 0 H} ]

noncomputable def onSurface : ℝ → ((ℝ × ℝ) × ℝ) → Prop :=
      fun H p => ∃ F ∈ faces H, p ∈ F

noncomputable def validChain : ℝ → List ((ℝ × ℝ) × ℝ) → Prop := fun H ch =>
      ∀ i (hi : i + 1 < ch.length), ∃ F ∈ faces H, ch[i] ∈ F ∧ ch[i + 1] ∈ F

noncomputable def segLen : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) → ℝ := fun p q =>
      Real.sqrt ((q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 + (q.2 - p.2) ^ 2)

noncomputable def chainLen : List ((ℝ × ℝ) × ℝ) → ℝ := fun ch =>
      ((ch.zip ch.tail).map fun pq => segLen pq.1 pq.2).sum

noncomputable def dSurf : ℝ → ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) → ℝ := fun H p q =>
      sInf {L : ℝ | ∃ ch : List ((ℝ × ℝ) × ℝ),
        ch.head? = some p ∧ ch.getLast? = some q ∧ validChain H ch ∧ L = chainLen ch}

noncomputable section

def r : ℝ := 1 / (2 * Real.sqrt 3)
def n (k : Fin 3) : XY :=
  if k = 0 then (-(Real.sqrt 3 / 2), 1/2)
  else if k = 1 then (0, -1)
  else (Real.sqrt 3 / 2, 1/2)

def rim : Set XY := ⋃ k, e k
def point (t z : ℝ) : Pt := ((t,0),z)

lemma r_pos : 0 < r := by unfold r; positivity

lemma unit_n (k : Fin 3) : (n k).1 ^ 2 + (n k).2 ^ 2 = 1 := by
  fin_cases k <;> norm_num [n, div_pow, Real.sq_sqrt]

lemma n_y (k : Fin 3) : (n k).2 ≠ 0 := by
  fin_cases k <;> norm_num [n]

lemma compact_e (k : Fin 3) : IsCompact (e k) := by
  rw [e, segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

lemma edge_eq (k : Fin 3) {a : XY} (ha : a ∈ e k) :
    (n k).1 * a.1 + (n k).2 * a.2 = r := by
  obtain ⟨s,t,_,_,hst,rfl⟩ := ha
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := by positivity
  fin_cases k <;> simp +decide [v, n, r] <;> field_simp <;> (try rw [hs]) <;> linarith

lemma tri (a b c : Pt) : segLen a c ≤ segLen a b + segLen b c := by
  let f : Pt → EuclideanSpace ℝ (Fin 3) := fun x => !₂[x.1.1,x.1.2,x.2]
  have eq (x y : Pt) : segLen x y = dist (f y) (f x) := by
    simp [segLen, EuclideanSpace.dist_eq, Fin.sum_univ_succ, Real.dist_eq, f, add_assoc]
  rw [eq, eq, eq, add_comm]
  exact dist_triangle _ _ _


def cap (t : ℝ) (a : XY) := Real.sqrt ((a.1 - t)^2 + a.2^2)
def mid (H : ℝ) (a b : XY) := Real.sqrt ((b.1 - a.1)^2 + (b.2 - a.2)^2 + H^2)
def cost (H t : ℝ) (p : XY × XY) := cap t p.1 + mid H p.1 p.2 + cap (-t) p.2

lemma cap_bound (t : ℝ) (k : Fin 3) {a : XY} (ha : a ∈ e k) :
    r - (n k).1 * t ≤ cap t a ∧
    (cap t a = r - (n k).1 * t →
      a.1 = t + (r - (n k).1 * t) * (n k).1) := by
  let u := (n k).1
  let w := (n k).2
  let d := r - u * t
  have hu : u^2 + w^2 = 1 := unit_n k
  have hd : u*(a.1-t) + w*a.2 = d := by
    dsimp [u,w,d]
    linarith [edge_eq k ha]
  have he : (a.1-t-d*u)^2 + (a.2-d*w)^2 =
      ((a.1-t)^2 + a.2^2) - d^2 := by
    linear_combination d^2 * hu - 2*d * hd
  constructor
  · apply Real.le_sqrt_of_sq_le
    change d^2 ≤ _
    linarith [sq_nonneg (a.1-t-d*u), sq_nonneg (a.2-d*w)]
  · intro h
    change a.1 = t + d*u
    have hs : d^2 = (a.1-t)^2 + a.2^2 := by
      rw [show d = cap t a from h.symm, cap, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a.2-d*w), sq_nonneg (a.1-t-d*u)]

lemma mid_bound (H : ℝ) (a b : XY) :
    H ≤ mid H a b ∧ (mid H a b = H → a.1 = b.1) := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    linarith [sq_nonneg (b.1-a.1), sq_nonneg (b.2-a.2)]
  · intro h
    have hs : H^2 = (b.1-a.1)^2 + (b.2-a.2)^2 + H^2 := by
      calc
        _ = mid H a b ^ 2 := congrArg (· ^ 2) h.symm
        _ = _ := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (b.2-a.2)]

-- For equal horizontal normal components the first-order shifts cancel.
-- For unequal ones use strict separation at zero displacement.
lemma strict_cost (H t : ℝ) (i j : Fin 3) {a b : XY}
    (ha : a ∈ e i) (hb : b ∈ e j)
    (hc : ((n i).1 = (n j).1 ∧ 0 < t) ∨ ((n i).1 ≠ (n j).1 ∧ t = 0)) :
    H + 2*r < cost H t (a,b) := by
  obtain ⟨ha₁,ha₂⟩ := cap_bound t i ha
  obtain ⟨hb₁,hb₂⟩ := cap_bound (-t) j hb
  obtain ⟨hm₁,hm₂⟩ := mid_bound H a b
  have cancel : (n i).1 * t + (n j).1 * (-t) = 0 := by
    rcases hc with ⟨h,_⟩ | ⟨_,h⟩ <;> rw [h] <;> ring
  change H + 2*r < cap t a + mid H a b + cap (-t) b
  by_contra! h
  have hA := ha₂ (by linarith)
  have hB := hb₂ (by linarith)
  have hM := hm₂ (by linarith)
  rcases hc with ⟨hij,ht⟩ | ⟨hij,rfl⟩
  · rw [hij] at hA
    have hpos : 0 < t * (1 - (n j).1 ^ 2) :=
      mul_pos ht (by linarith [unit_n j, sq_pos_of_ne_zero (n_y j)])
    linarith only [hpos, hA, hB, hM]
  · apply hij
    apply mul_left_cancel₀ r_pos.ne'
    linarith only [hA,hB,hM]

lemma cost_cont (H : ℝ) : Continuous (fun z : ℝ × (XY × XY) => cost H z.1 z.2) := by
  unfold cost cap mid
  fun_prop

lemma eventually_strict (H : ℝ) (i j : Fin 3) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ e i ×ˢ e j, H + 2*r < cost H t p := by
  by_cases h : (n i).1 = (n j).1
  · filter_upwards [self_mem_nhdsWithin] with t ht p hp
    exact strict_cost H t i j hp.1 hp.2 (.inl ⟨h,ht⟩)
  let U := {z : ℝ × (XY × XY) | H + 2*r < cost H z.1 z.2}
  have ho : IsOpen U := isOpen_lt continuous_const (cost_cont H)
  have hsub : ({0} : Set ℝ) ×ˢ (e i ×ˢ e j) ⊆ U := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    exact strict_cost H t i j hp.1 hp.2 (.inr ⟨h,ht⟩)
  obtain ⟨u,v',hu,_,h0,hv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton ((compact_e i).prod (compact_e j)) ho hsub
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (h0 rfl))] with t ht p hp
  exact huv (show (t,p) ∈ u ×ˢ v' from ⟨ht,hv hp⟩)

lemma step_len (p q : Pt) (l : List Pt) :
    chainLen (p :: q :: l) = segLen p q + chainLen (q :: l) := by
  simp [chainLen]

lemma chord {p q : Pt} {l : List Pt} (hl : (p :: l).getLast? = some q) :
    segLen p q ≤ chainLen (p :: l) := by
  induction l generalizing p with
  | nil =>
    simp at hl
    subst q
    simp [segLen, chainLen]
  | cons a l ih =>
    rw [step_len]
    exact (tri p a q).trans (add_le_add_right (ih hl) _)

lemma tail_valid {p a : Pt} {l : List Pt} {H : ℝ}
    (hc : validChain H (p :: a :: l)) : validChain H (a :: l) := by
  intro i hi
  exact hc (i+1) (by simpa using hi)

lemma crossing {p a : Pt} {l : List Pt} {H : ℝ}
    (hc : validChain H (p :: a :: l)) (hne : p.2 ≠ a.2) :
    p.1 ∈ rim ∧ a.1 ∈ rim := by
  obtain ⟨F,hF,hp,ha⟩ := hc 0 (by simp)
  simp only [faces, List.mem_cons, List.not_mem_nil, or_false] at hF
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hp ha
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact (hne (hp.2.trans ha.2.symm)).elim
  · exact (hne (hp.2.trans ha.2.symm)).elim
  · exact ⟨mem_iUnion.mpr ⟨0,hp.1⟩,mem_iUnion.mpr ⟨0,ha.1⟩⟩
  · exact ⟨mem_iUnion.mpr ⟨1,hp.1⟩,mem_iUnion.mpr ⟨1,ha.1⟩⟩
  · exact ⟨mem_iUnion.mpr ⟨2,hp.1⟩,mem_iUnion.mpr ⟨2,ha.1⟩⟩

-- Stop at the first point of the chain on the upper cap.
lemma enter_top {p q : Pt} {l : List Pt} {H : ℝ}
    (hl : (p :: l).getLast? = some q) (hc : validChain H (p :: l))
    (hp : p.2 ≠ H) (hq : q.2 = H) :
    ∃ b ∈ rim, segLen p (b,H) + segLen (b,H) q ≤ chainLen (p :: l) := by
  induction l generalizing p with
  | nil =>
    simp at hl
    exact (hp (hl ▸ hq)).elim
  | cons a l ih =>
    rw [step_len]
    by_cases ha : a.2 = H
    · refine ⟨a.1,(crossing hc (by rw [ha]; exact hp)).2,?_⟩
      rw [← ha, Prod.mk.eta]
      exact add_le_add_right (chord (p := a) (l := l) hl) _
    · obtain ⟨b,hb,hle⟩ := ih hl (tail_valid hc) ha
      exact ⟨b,hb,by linarith [tri p a (b,H)]⟩

lemma two_rims {p q : Pt} {l : List Pt} {H : ℝ} (hH : 0 < H)
    (hl : (p :: l).getLast? = some q) (hc : validChain H (p :: l))
    (hp : p.2 = 0) (hq : q.2 = H) :
    ∃ a ∈ rim, ∃ b ∈ rim, segLen p (a,0) + segLen (a,0) (b,H) +
      segLen (b,H) q ≤ chainLen (p :: l) := by
  induction l generalizing p with
  | nil =>
    simp at hl
    subst q
    linarith
  | cons x l ih =>
    by_cases hx : x.2 = 0
    · obtain ⟨a,ha,b,hb,hle⟩ := ih hl (tail_valid hc) hx
      rw [step_len]
      exact ⟨a,ha,b,hb,by linarith [tri p x (a,0)]⟩
    · obtain ⟨b,hb,hle⟩ := enter_top hl hc (by linarith) hq
      refine ⟨p.1,(crossing hc (by rw [hp]; exact Ne.symm hx)).1,b,hb,?_⟩
      rw [← hp, Prod.mk.eta, show segLen p p = 0 by simp [segLen], zero_add]
      exact hle

def foot : XY := (0,-r)

lemma foot_T : foot ∈ T := by
  simp only [foot,T,mem_setOf_eq,neg_neg,mul_zero,zero_add]
  change r ≤ r ∧ (1/2 : ℝ) * -r ≤ r ∧ (1/2 : ℝ) * -r ≤ r
  constructor
  · exact le_rfl
  constructor <;> linarith [r_pos]

lemma foot_edge : foot ∈ e 1 := by
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  ext <;> simp +decide [v,foot,r] <;> ring

lemma foot_rim : foot ∈ rim := mem_iUnion.mpr ⟨1,foot_edge⟩

def walk (H t : ℝ) : List Pt := [point t 0,(foot,0),(foot,H),point (-t) H]

lemma walk_valid {H t : ℝ} (hH : 0 < H) (hp : (t,0) ∈ T) (hq : (-t,0) ∈ T) :
    validChain H (walk H t) := by
  intro i hi
  simp only [walk, List.length_cons, List.length_nil] at hi
  have hi' : i ≤ 2 := by omega
  interval_cases i
  · exact ⟨{p | p.1 ∈ T ∧ p.2 = 0}, by simp [faces], ⟨hp,rfl⟩, ⟨foot_T,rfl⟩⟩
  · exact ⟨{p | p.1 ∈ e 1 ∧ p.2 ∈ Icc 0 H}, by simp [faces],
      ⟨foot_edge, le_rfl,hH.le⟩, ⟨foot_edge,hH.le,le_rfl⟩⟩
  · exact ⟨{p | p.1 ∈ T ∧ p.2 = H}, by simp [faces], ⟨foot_T,rfl⟩, ⟨hq,rfl⟩⟩

lemma zero_T : ((0,0) : XY) ∈ T := by
  simpa [T,r] using r_pos.le

lemma center_upper {H : ℝ} (hH : 0 < H) :
    dSurf H ((0,0),0) ((0,0),H) ≤ H + 2*r := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro L ⟨l,_,_,_,rfl⟩
    apply List.sum_nonneg
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact Real.sqrt_nonneg _
  · refine ⟨walk H 0,rfl,?_,walk_valid hH zero_T (by simpa using zero_T),?_⟩
    · simp [walk,point]
    · simp [walk,chainLen,segLen,point,foot,Real.sqrt_sq r_pos.le,Real.sqrt_sq hH.le]
      ring

lemma small_T : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t,0) ∈ T ∧ (-t,0) ∈ T := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), (Real.sqrt 3 / 2) * t < r :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using r_pos))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
  have hn : 0 ≤ Real.sqrt 3 / 2 * t :=
    mul_nonneg (by positivity) (le_of_lt (show 0 < t from ht'))
  simp only [T,mem_setOf_eq,neg_zero,mul_zero,add_zero]
  unfold r at ht
  refine ⟨⟨r_pos.le,ht.le,?_⟩,⟨r_pos.le,?_,?_⟩⟩ <;> linarith

lemma choose_pair (H : ℝ) :
    ∃ t : ℝ, (t,0) ∈ T ∧ (-t,0) ∈ T ∧
      ∀ p ∈ rim ×ˢ rim, H + 2*r < cost H t p := by
  have allEdges : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : Fin 3,
      ∀ p ∈ e i ×ˢ e j, H + 2*r < cost H t p :=
    eventually_all.mpr fun i => eventually_all.mpr (eventually_strict H i)
  obtain ⟨t,⟨hp,hq⟩,ht⟩ := (small_T.and allEdges).exists
  refine ⟨t,hp,hq,?_⟩
  intro p h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h.1
  obtain ⟨j,hj⟩ := mem_iUnion.mp h.2
  exact ht i j p ⟨hi,hj⟩

lemma cost_eq (H t : ℝ) (a b : XY) :
    cost H t (a,b) = segLen (point t 0) (a,0) + segLen (a,0) (b,H) +
      segLen (b,H) (point (-t) H) := by
  simp [cost,cap,mid,segLen,point,sub_sq_comm (-t) b.1]

lemma lower {H t : ℝ} (hH : 0 < H) (hp : (t,0) ∈ T) (hq : (-t,0) ∈ T)
    (ht : ∀ p ∈ rim ×ˢ rim, H + 2*r < cost H t p) :
    H + 2*r < dSurf H (point t 0) (point (-t) H) := by
  have hk : IsCompact rim := isCompact_iUnion compact_e
  have hcont : Continuous (cost H t) :=
    (cost_cont H).comp (continuous_const.prodMk continuous_id)
  obtain ⟨p,hm,hmin⟩ := (hk.prod hk).exists_isMinOn
    ⟨(foot,foot),foot_rim,foot_rim⟩ hcont.continuousOn
  apply lt_of_lt_of_le (ht p hm)
  apply le_csInf
  · exact ⟨_, walk H t, rfl, rfl, walk_valid hH hp hq, rfl⟩
  rintro L ⟨l,hh,hl,hc,rfl⟩
  cases l with
  | nil => simp at hh
  | cons x xs =>
    simp at hh
    subst x
    obtain ⟨a,ha,b,hb,hle⟩ := two_rims hH hl hc rfl rfl
    have hm' : cost H t p ≤ cost H t (a,b) :=
      hmin (show (a,b) ∈ rim ×ˢ rim from ⟨ha,hb⟩)
    rw [← cost_eq] at hle
    exact hm'.trans hle

end
end Prism428356

open Prism428356 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428356.main) := by
  change ¬ ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    ∀ p q : Pt, onSurface H p → onSurface H q →
      dSurf H p q ≤ dSurf H ((0,0),0) ((0,0),H)
  rintro ⟨H,hH,h⟩
  obtain ⟨t,hp,hq,ht⟩ := choose_pair H
  have a : onSurface H (point t 0) :=
    ⟨{p | p.1 ∈ T ∧ p.2 = 0}, by simp [faces], hp, rfl⟩
  have b : onSurface H (point (-t) H) :=
    ⟨{p | p.1 ∈ T ∧ p.2 = H}, by simp [faces], hq, rfl⟩
  exact (lower hH hp hq ht).not_ge ((h H le_rfl _ _ a b).trans (center_upper hH))

