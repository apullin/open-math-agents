import OMAStatements.S_mo_328671

-- Problem: mo-328671
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_328671 Complex Finset
open scoped Classical
noncomputable section
namespace Lattice328671
variable {n : ℕ}

-- Closure of the integral real coordinates.
@[simp] lemma w0 : whole 0 := ⟨0, by simp⟩
@[simp] lemma w1 : whole 1 := ⟨1, by simp⟩
lemma wa {a b : ℝ} (h : whole a) (k : whole b) : whole (a+b) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i+j, by simp⟩
lemma wn {a : ℝ} (h : whole a) : whole (-a) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨-i, by simp⟩
@[simp] lemma wneg {a : ℝ} : whole (-a) ↔ whole a :=
  ⟨fun h => by simpa using wn h, wn⟩
lemma ws {a b : ℝ} (h : whole a) (k : whole b) : whole (a-b) := by
  rw [sub_eq_add_neg]
  exact wa h (wn k)
lemma wm {a b : ℝ} (h : whole a) (k : whole b) : whole (a*b) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i*j, by simp⟩
lemma w2 {a : ℝ} (h : whole a) : whole (2*a) := by
  rw [two_mul]
  exact wa h h
lemma wsum {f : Fin n → ℝ} (h : ∀ i, whole (f i)) : whole (∑ i, f i) := by
  choose g hg using h
  exact ⟨∑ i, g i, by simp [hg]⟩

def J : ℂ := (Real.sqrt 2 : ℂ) * I
lemma rootpos : 0 < Real.sqrt 2 := by positivity
@[simp] lemma jr : J.re = 0 := by simp [J]
@[simp] lemma jy : y J = 1 := by simp [y, J, rootpos.ne']
@[simp] lemma yz : y 0 = 0 := by simp [y]
@[simp] lemma yo : y 1 = 0 := by simp [y]
@[simp] lemma ya (z w : ℂ) : y (z+w) = y z + y w := by simp [y,add_div]
@[simp] lemma ys (z w : ℂ) : y (z-w) = y z - y w := by simp [y,sub_div]
@[simp] lemma yn (z : ℂ) : y (-z) = -y z := by simp [y, neg_div]
@[simp] lemma rz : rect 0 := by simp [rect]
@[simp] lemma ro : rect 1 := by simp [rect]
@[simp] lemma rj : rect J := by simp [rect]

lemma ga {u v : V n} (hu : grid u) (hv : grid v) : grid (u+v) := by
  simp only [grid, rect, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_re, add_im, ya]
  exact ⟨wa hu.1 hv.1, wa hu.2.1 hv.2.1,
    ⟨wa hu.2.2.1.1 hv.2.2.1.1, wa hu.2.2.1.2 hv.2.2.1.2⟩,
    fun j => ⟨wa (hu.2.2.2 j).1 (hv.2.2.2 j).1, wa (hu.2.2.2 j).2 (hv.2.2.2 j).2⟩⟩

lemma gp {u : V n} (h : grid u) : periods u :=
  ⟨w2 h.1,h.2.1,ws h.2.2.1.1 h.1,h.2.2.1.2,h.2.2.2⟩

lemma pg {u : V n} (h : periods u) : grid (u+u) := by
  simp only [grid, rect, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_re, add_im, ya]
  refine ⟨by simpa [two_mul] using h.1, wa h.2.1 h.2.1, ⟨?_, wa h.2.2.2.1 h.2.2.2.1⟩,
    fun j => ⟨wa (h.2.2.2.2 j).1 (h.2.2.2.2 j).1, wa (h.2.2.2.2 j).2 (h.2.2.2.2 j).2⟩⟩
  convert wa (w2 h.2.2.1) h.1 using 1
  ring

lemma ps {u v : V n} (hu : periods u) (hv : periods v) : periods (u-v) := by
  simp only [periods, rect, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_re, sub_im, ys, mul_sub]
  refine ⟨ws hu.1 hv.1, ws hu.2.1 hv.2.1, ?_, ws hu.2.2.2.1 hv.2.2.2.1,
    fun j => ⟨ws (hu.2.2.2.2 j).1 (hv.2.2.2.2 j).1, ws (hu.2.2.2.2 j).2 (hv.2.2.2.2 j).2⟩⟩
  convert ws hu.2.2.1 hv.2.2.1 using 1
  ring

lemma fp : full (periods (n := n)) :=
  ⟨by simp [periods], fun _ _ => ps, fun _ h => gp (ga h h), fun _ => pg⟩

lemma gwr {z w : ℂ} (h : rect z) (k : rect w) : whole (area z w) :=
  ws (wm h.1 k.2) (wm h.2 k.1)
lemma gg {u v : V n} (hu : grid u) (hv : grid v) : whole (E u v) :=
  wa (wa (ws (wm hu.1 hv.2.1) (wm hu.2.1 hv.1)) (gwr hu.2.2.1 hv.2.2.1))
    (wsum fun j => gwr (hu.2.2.2 j) (hv.2.2.2 j))
-- The chart derivatives at zero project onto two disjoint coordinate axes.
lemma liftzero (a : V n) : lifts a ↔ a = 0 := by
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have h1 := hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : V n))
    have h2 := hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : V n))
    have h21 := h2.fst
    have h22 := h2.snd
    unfold first at hu
    unfold second at hv
    erw [(h1.prodMk ((h1.mul h21).prodMk (h1.smul h22))).fderiv] at hu
    erw [((h1.mul h21).prodMk (h21.prodMk (h21.smul h22))).fderiv] at hv
    simp at hu hv
    have eq := hu.trans hv.symm
    have hz := congrArg Prod.fst eq
    change u.1 = 0 at hz
    rw [← hu, hz]
    rfl
  · rintro rfl
    exact ⟨⟨0, map_zero _⟩, ⟨0, map_zero _⟩⟩

lemma skew (u v : V n) : E u v = -E v u := by
  have h (z w : ℂ) : area z w = -area w z := by unfold area; ring
  unfold E
  rw [h u.2.1 v.2.1, sum_congr (s₁ := univ) rfl (fun j _ => h (u.2.2 j) (v.2.2 j)), sum_neg_distrib]
  ring
lemma ea (u v w : V n) : E (u+v) w = E u w + E v w := by
  have h (z t a : ℂ) : area (z+t) a = area z a + area t a := by
    simp only [area,add_re,ya]
    ring
  simp only [E, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_re, add_im, h, sum_add_distrib]
  ring
lemma es (u v w : V n) : E u (v-w) = E u v - E u w := by
  have h (z t a : ℂ) : area z (t-a) = area z t - area z a := by
    simp only [area,sub_re,ys]
    ring
  simp only [E, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_re, sub_im, h, sum_sub_distrib]
  ring
lemma ed (u v : V n) : E u (v+v) = 2 * E u v := by
  rw [skew, ea, skew v u]
  ring

lemma pp {u v : V n} (hu : periods u) (hv : periods v) : whole (2 * E u v) := by
  have h := wa (wa (ws (wm hu.1 hv.2.1) (wm hu.2.1 hv.1))
    (ws (wm (pg hu).2.2.1.1 hv.2.2.2.1) (wm hu.2.2.2.1 (pg hv).2.2.1.1)))
    (w2 (wsum fun j => gwr (hu.2.2.2.2 j) (hv.2.2.2.2 j)))
  simp only [Prod.snd_add,Prod.fst_add,add_re] at h
  unfold E
  unfold area at *
  convert h using 1
  ring

-- Coordinate probes also work with an empty tail.
def spike (i : Fin n) (z : ℂ) : V n := (0,0,fun j => if j = i then z else 0)

lemma gsp (i : Fin n) {z : ℂ} (hz : rect z) : grid (spike i z) := by
  simp only [spike,grid]
  refine ⟨by simp,by simp,rz,fun j => ?_⟩
  split
  · exact hz
  · exact rz

lemma esp (i : Fin n) (z : ℂ) (v : V n) : E (spike i z) v = area z (v.2.2 i) := by
  have h (j : Fin n) : area (if j = i then z else 0) (v.2.2 j) =
      if j = i then area z (v.2.2 j) else 0 := by
    split <;> simp [area]
  simp [E,spike,h,show area 0 v.2.1 = 0 by simp [area]]

lemma tailtest {v : V n} (h : ∀ i z, rect z → whole (E (spike i z) v)) :
    ∀ i, rect (v.2.2 i) := by
  intro i
  constructor
  · simpa [esp,area] using h i J rj
  · simpa [esp,area] using h i 1 ro

lemma dg {v : V n} (h : dual periods v) : grid v := by
  refine ⟨?_,?_,⟨?_,?_⟩,tailtest (fun i z hz => h _ (gp (gsp i hz)))⟩
  · simpa [E,area] using h (I,0,0) (gp (by simp [grid]))
  · simpa [E,area] using h (1,0,0) (gp (by simp [grid]))
  · simpa [E,area] using h (0,J,0) (gp (by simp [grid]))
  · simpa [E,area] using h (0,1,0) (gp (by simp [grid]))

-- The extra generator (1/2, 1/2, 0) imposes one parity condition on the grid.
lemma dpar {v : V n} (h : dual periods v) :
    whole ((v.1.im + y v.2.1)/2) := by
  have hh := h (1/2,1/2,0) (by norm_num [periods,y,rect,w0,w1])
  simp [E,area,y] at hh
  unfold y
  convert hh using 1
  ring

-- Conversely, split the second real coordinate as the first plus an integer.
lemma mkd {v : V n} (hv : grid v) (hp : whole ((v.1.im + y v.2.1)/2)) :
    dual periods v := by
  intro u hu
  have h := wa (ws (wa (ws (wm hu.1 hp) (wm hu.2.1 hv.1))
    (wm hu.2.2.1 hv.2.2.1.2)) (wm hu.2.2.2.1 hv.2.2.1.1))
    (wsum fun j => gwr (hu.2.2.2.2 j) (hv.2.2.2 j))
  unfold E
  unfold area at *
  convert h using 1
  ring

lemma fd : full (dual (periods (n := n))) := by
  refine ⟨mkd (by simp [grid]) (by simp), ?_, ?_, fun _ h => ga (dg h) (dg h)⟩
  · intro u v hu hv w hw
    rw [es]
    exact ws (hu w hw) (hv w hw)
  · intro u hu v hv
    rw [ed, two_mul, ← ea]
    exact gg (pg hv) hu

-- The two imaginary probes 2i and (i,-J) detect precisely the real period conditions.
lemma bd (v : V n) : dual (dual periods) v ↔ periods v := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,tailtest (fun i z hz => h _ (mkd (gsp i hz) (by simp [spike])))⟩
    · have ht := h (I+I,0,0) (mkd (by simpa [grid] using
        (show whole (1+1) from wa w1 w1)) (by norm_num))
      convert wn ht using 1
      norm_num [E,area]
    · simpa [E,area] using h (1,0,0) (mkd (by simp [grid]) (by simp))
    · have ht := h (I,-J,0) (mkd (by simp [grid,rect]) (by simp))
      convert ht using 1
      simp [E,area]
      ring
    · simpa [E,area] using h (0,1,0) (mkd (by simp [grid]) (by simp))
  · intro hv u hu
    rw [skew]
    exact wn (hu v hv)

-- The signed swap (v,w) ↦ (w,-v) preserves the symmetric pairing by skewness of E.
lemma muk : mukai (periods (n := n)) (dual periods) := by
  refine ⟨(LinearEquiv.prodComm ℂ (V n) (V n)).trans
    ((LinearEquiv.refl ℂ (V n)).prodCongr (LinearEquiv.neg ℂ)), ?_, ?_⟩
  · intro v
    change _ ↔ dual periods v.2 ∧ dual (dual periods) (-v.1)
    have pn (u : V n) (h : periods u) : periods (-u) := by
      simpa using ps fp.1 h
    rw [bd]
    exact ⟨fun h => ⟨h.2,pn _ h.1⟩, fun h => ⟨by simpa using pn _ h.2,h.1⟩⟩
  · intro v w
    change E v.2 (-w.1) + E w.2 (-v.1) = E v.1 w.2 + E w.1 v.2
    have en (a b : V n) : E a (-b) = -E a b := by
      simpa [E,area] using es a 0 b
    rw [en,en,skew v.2,skew w.2]
    ring

lemma rot (u v : V n) : E (I • u) (I • v) = E u v := by
  have h (z w : ℂ) : area (I * z) (I * w) = area z w := by
    simp [area,y]
    ring
  simp only [E,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,h,I_mul_re,I_mul_im]
  ring

lemma pos (u : V n) (hu : u ≠ 0) : 0 < E u (I • u) := by
  have formula (z : ℂ) : area z (I*z) = (z.re^2 + z.im^2) / Real.sqrt 2 := by
    simp [area,y]
    ring
  have nn (z : ℂ) : 0 ≤ area z (I*z) := by rw [formula]; positivity
  have nz (z : ℂ) (h : area z (I*z) ≤ 0) : z = 0 := by
    rw [formula, div_le_iff₀ rootpos] at h
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hs := sum_nonneg (s := univ) (fun j _ => nn (u.2.2 j))
  have ht := nn u.2.1
  simp only [E,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,I_mul_re,I_mul_im]
  by_contra! h
  have hh : 0 ≤ u.1.re * u.1.re - u.1.im * -u.1.im := by
    nlinarith [sq_nonneg u.1.re, sq_nonneg u.1.im]
  apply hu
  refine Prod.ext ?_ (Prod.ext (nz _ (by linarith)) ?_)
  · apply Complex.ext <;> simp <;> nlinarith [sq_nonneg u.1.re, sq_nonneg u.1.im]
  · funext j
    have hj := single_le_sum (f := fun k => area (u.2.2 k) (I * u.2.2 k))
      (fun k _ => nn _) (mem_univ j)
    exact nz _ (by linarith)

lemma iz {x : ℝ} (hx : whole x) (h : whole (x * Real.sqrt 2)) : x = 0 := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨k,hk⟩ := h
  by_cases hm : m = 0
  · simp [hm]
  · exact False.elim ((irrational_sqrt_two.intCast_mul hm).ne_int k hk)

-- Both real coordinates must be integral multiples of sqrt 2 as well as integers.
lemma rectZero (z : ℂ) (h : rect z) (hi : rect (I*z)) : z = 0 := by
  have hi' : whole z.im := by simpa using hi.1
  have ht : whole (z.re / Real.sqrt 2) := by simpa [y] using hi.2
  have aux (x : ℝ) (a : whole x) (b : whole (x / Real.sqrt 2)) : x = 0 := by
    have eq := iz b (by rwa [div_mul_cancel₀ _ rootpos.ne'])
    simpa [div_eq_zero_iff, rootpos.ne'] using eq
  exact Complex.ext (aux _ h.1 ht) (aux _ hi' h.2)

def axis (n : ℕ) (z : ℂ) : V n := (z,0,0)

lemma forceAxis (v : V n) (h : dual periods v) (hi : dual periods (I • v)) :
    v = axis n v.1 := by
  have hv := dg h
  have hw := dg hi
  exact Prod.ext rfl (Prod.ext (rectZero _ hv.2.2.1 hw.2.2.1)
    (funext fun j => rectZero _ (hv.2.2.2 j) (hw.2.2.2 j)))

lemma axd (z : ℂ) : dual periods (axis n z) ↔ whole z.re ∧ whole (z.im / 2) := by
  constructor
  · intro h
    exact ⟨(dg h).1, by simpa [axis] using dpar h⟩
  · rintro ⟨hr,hi⟩
    have hi' : whole z.im := by convert w2 hi using 1; ring
    exact mkd ⟨hr,hi',rz,fun _ => rz⟩ (by simpa [axis] using hi)

lemma evenSum (a b : ℝ) (ha : whole a) (hb : whole b) :
    whole (a/2) ∨ whole (b/2) ∨ whole ((a+b)/2) := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  rcases Int.even_or_odd i with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact Or.inl ⟨k, by rw [hk]; push_cast; ring⟩
  rcases Int.even_or_odd j with ⟨l,hl⟩ | ⟨l,hl⟩
  · exact Or.inr (Or.inl ⟨l, by rw [hl]; push_cast; ring⟩)
  · exact Or.inr (Or.inr ⟨k+l+1, by rw [hk,hl]; push_cast; ring⟩)

lemma nohalf : ¬whole (1/2) := by
  rintro ⟨k,hk⟩
  have h : 2*k = 1 := by exact_mod_cast (show 2*(k:ℝ) = 1 by linarith)
  omega

lemma axis_add (z w : ℂ) : axis n z + axis n w = axis n (z+w) := by
  simp [axis]
lemma axis_I (z : ℂ) : I • axis n z = axis n (I*z) := by
  simp [axis,smul_eq_mul]

-- Twice v and its rotation lie in the dual. Thus v lies on the square axis, with
-- integral coordinates. At least one of the two imaginary parts or their sum is even.
lemma torsionChoice (v : V n) (h : dual periods (v+v)) (hi : dual periods (I • (v+v))) :
    dual periods v ∨ dual periods (I • v) ∨ dual periods (v + I • v) := by
  have hv : v = axis n v.1 := by
    apply smul_right_injective (V n) (show (2 : ℂ) ≠ 0 by norm_num)
    simp only [two_smul, axis_add]
    exact forceAxis _ h hi
  rw [hv, axis_add] at h hi
  rw [axis_I, axd] at hi
  rw [axd] at h
  have him : whole v.1.im := by
    convert h.2 using 1
    simp only [add_im]
    ring
  have hre : whole v.1.re := by
    convert hi.2 using 1
    simp only [I_mul_im,add_re]
    ring
  rw [hv, axis_I, axis_add, axd, axd, axd]
  simp only [I_mul_re, I_mul_im, add_re, add_im]
  rcases evenSum _ _ him hre with ha | hb | hc
  · exact Or.inl ⟨hre,ha⟩
  · exact Or.inr (Or.inl ⟨wn him,hb⟩)
  · exact Or.inr (Or.inr ⟨wa hre (wn him),hc⟩)

-- Try the three nonzero half-period classes supported on the square axis.
lemma killed (F : V n →ₗ[ℂ] V n) (h : ∀ v, periods v → dual periods (F v)) :
    ∃ v, ¬periods v ∧ periods (v+v) ∧ dual periods (F v) := by
  let p := axis n (1/2)
  have hp : periods (p+p) := by
    apply gp
    norm_num [p,axis,grid]
  have hi : periods (I • p + I • p) := by
    apply gp
    norm_num [p,axis,grid,smul_eq_mul]
  have hs : periods (p + I • p + (p + I • p)) := by
    apply gp
    norm_num [p,axis,grid,smul_eq_mul]
  have hd := h _ hp
  have he := h _ hi
  rw [map_add] at hd
  rw [← smul_add, map_smul, map_add] at he
  rcases torsionChoice _ hd he with a | b | c
  · refine ⟨p,fun k => nohalf ?_,hp,a⟩
    simpa [p,axis] using k.2.2.1
  · refine ⟨I • p,fun k => nohalf ?_,hi,by rwa [map_smul]⟩
    simpa [p,axis,smul_eq_mul] using k.2.1
  · refine ⟨p + I • p,fun k => nohalf ?_,hs,by rwa [map_add,map_smul]⟩
    simpa [p,axis,smul_eq_mul] using k.2.1

-- The lift condition kills the first map, leaving the second to detect periods alone.
lemma noPic : ¬admitsPic (periods (n := n)) (dual periods) := by
  rintro ⟨F,G,hl,h⟩
  have hg : ∀ v, periods v → dual periods (G v) :=
    fun v hv => ((h v).mp ((bd v).mpr hv)).2
  obtain ⟨v,hv,_,hd⟩ := killed G hg
  have hf : periods (F v) := by
    rw [(liftzero _).mp (hl v)]
    exact fp.1
  exact hv ((bd v).mp ((h v).mpr ⟨hf,hd⟩))

end Lattice328671
end

open Lattice328671

theorem OMA.solution : type_of% @OMA.S_mo_328671.main := by
  intro n
  exact ⟨fp, fd, bd, fun u v => ⟨skew u v, rot u v⟩, pos, fun _ _ => pp,
    fun _ _ hu hv => gg (dg hu) (dg hv), muk, liftzero, killed, noPic⟩

