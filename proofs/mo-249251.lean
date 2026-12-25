import OMAStatements.S_mo_249251

-- Problem: mo-249251
-- Credit: @apullin

noncomputable section
open OMA.S_mo_249251 Filter Topology Finset
open scoped ZeroAtInfty ComplexConjugate
namespace Column

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev A := pointed Circle 1
abbrev B := Coef 3 2
abbrev M := Mor Circle 1 3 2

def gen : A :=
  ⟨ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
    ⟨fun z : Circle => (z : ℂ) - 1, by fun_prop⟩, show (↑(1 : Circle) : ℂ) - 1 = 0 by simp⟩

lemma unit_norm (z : ℂ) : star z * z = 1 ↔ ‖z‖ = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_eq_one]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

lemma gen_eq : star gen * gen + star gen + gen = (0 : A) := by
  apply Subtype.ext
  apply ZeroAtInftyContinuousMap.ext
  intro z
  change star ((z : ℂ) - 1) * (z - (1 : ℂ)) + star ((z : ℂ) - 1) + ((z : ℂ) - 1) = 0
  rw [star_sub, star_one]
  linear_combination (unit_norm z).mpr z.norm_coe

local instance : PartialOrder C₀(E, ℂ) := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing C₀(E, ℂ) := CStarAlgebra.spectralOrderedRing _
lemma lift_matrix (x : B) (hx : IsStarNormal x) (hu : star x * x + star x + x = 0) :
    ∃ φ : M, φ gen = x := by
  let s := quasispectrum ℂ x
  let j := ContinuousMapZero.id (quasispectrum ℂ x)
  have eq : star j * j + star j + j = 0 := by
    apply cfcₙHom_injective (R := ℂ) hx
    simp only [map_add, map_mul, map_star, map_zero, j, cfcₙHom_id, hu]
  let u : s → Circle := fun z => ⟨z.val + 1, by
    have h := DFunLike.congr_fun eq z
    change star z.val * z.val + star z.val + z.val = 0 at h
    change z.val + 1 ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right]
    have hn : star (z.val + 1) * (z.val + 1) = 1 := by
      rw [star_add, star_one]
      linear_combination h
    exact (unit_norm _).mp hn⟩
  have u0 : u 0 = 1 := Subtype.ext (show (0 : ℂ) + 1 = 1 by simp)
  have uc : Continuous u := by unfold u; fun_prop
  let r : A →⋆ₙₐ[ℂ] ContinuousMapZero s ℂ :=
    { toFun := fun f => ⟨⟨fun z => f.val (u z), (map_continuous f.val).comp uc⟩, by
        change f.val (u 0) = 0
        rw [u0]
        exact f.property⟩
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  have e : r gen = j := by
    apply ContinuousMapZero.ext
    intro z
    exact add_sub_cancel_right z.val 1
  exact ⟨(cfcₙHom (R := ℂ) hx).comp r, by
    change cfcₙHom hx (r gen) = x
    rw [e]
    exact cfcₙHom_id hx⟩



abbrev Z := C₀(E, ℂ)

def mat (a b : Z) : B :=
  CStarMatrix.ofMatrix !![a, -star b; b, star a]

lemma mat_ok (a b : Z) (h : star a * a + star b * b + star a + a = 0) :
    IsStarNormal (mat a b) ∧
    star (mat a b) * mat a b + star (mat a b) + mat a b = 0 := by
  constructor
  · refine ⟨?_⟩
    change star (mat a b) * mat a b = mat a b * star (mat a b)
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.star_apply, mat] <;> apply ZeroAtInftyContinuousMap.ext <;> intro v <;> simp <;> ring
  · ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.star_apply, mat] <;>
      apply ZeroAtInftyContinuousMap.ext <;> intro v <;>
      have hv := DFunLike.congr_fun h v <;> simp at hv ⊢ <;> first | ring1 | linear_combination hv

def scale (v : E) : ℝ := 2 / (1 + ‖v‖ ^ 2)
def u (v : E) : ℂ := ⟨-scale v, scale v * v 0⟩
def w (v : E) : ℂ := ⟨scale v * v 1, scale v * v 2⟩

lemma uw_sq (v : E) : ‖u v‖ ^ 2 + ‖w v‖ ^ 2 = 2 * scale v := by
  have eq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, add_assoc]
  simp only [Complex.sq_norm, Complex.normSq_apply, u, w, scale]
  have hp : 0 < 1 + ‖v‖ ^ 2 := by positivity
  field_simp
  nlinarith

lemma uw_rel (v : E) : star (u v) * u v + star (w v) * w v + star (u v) + u v = 0 := by
  have eq := uw_sq v
  simp only [Complex.sq_norm, Complex.normSq_apply] at eq
  apply Complex.ext <;> simp [Complex.star_def]
  · change _ + -scale v + -scale v = 0
    linarith
  · ring

lemma decay (f : E → ℂ) (hf : ∀ v, ‖f v‖ ^ 2 ≤ 2 * scale v) :
    Tendsto f (cocompact E) (𝓝 0) := by
  have hs : Tendsto scale (cocompact E) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := squeeze_zero (fun v => sq_nonneg ‖f v‖) hf
    (by simpa using hs.const_mul 2)
  simpa using ht.sqrt

def U : Z := ⟨⟨u, by
  unfold u scale
  refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun v : E => ((u v).re, (u v).im)) ?_
  simp only [u, w, scale]
  fun_prop (disch := intro v; positivity)⟩, decay u (fun v => by nlinarith [uw_sq v, sq_nonneg ‖w v‖])⟩
def W : Z := ⟨⟨w, by
  unfold w scale
  refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun v : E => ((w v).re, (w v).im)) ?_
  simp only [u, w, scale]
  fun_prop (disch := intro v; positivity)⟩, decay w (fun v => by nlinarith [uw_sq v, sq_nonneg ‖u v‖])⟩

lemma witness : ∃ φ : M, φ gen = mat U W := by
  have h := mat_ok U W (ZeroAtInftyContinuousMap.ext uw_rel)
  exact lift_matrix _ h.1 h.2

section
variable {P : Type} [AddCommMonoid P]

def d1 (k : P → ℤ) (p a : P) := k (p + a) - k p

def d2 (h k : P → ℤ) (p a b : P) :=
  d1 h p a * d1 k (p+a) b - d1 h p b * d1 k (p+b) a

def d3 (g h k : P → ℤ) (p a b c : P) :=
  d1 g p a * d2 h k (p+a) b c - d1 g p b * d2 h k (p+b) a c +
  d1 g p c * d2 h k (p+c) a b

lemma closed2 (h k : P → ℤ) (p a b c : P) :
    d2 h k (p+a) b c - d2 h k p b c - (d2 h k (p+b) a c - d2 h k p a c) +
    (d2 h k (p+c) a b - d2 h k p a b) = 0 := by
  simp only [d2, d1, add_right_comm p a b, add_right_comm p a c, add_right_comm p b c,
    add_right_comm (p+b) a c, add_right_comm (p+c) a b]
  ring

lemma expand3 (g h k : P → ℤ) (p a b c : P) :
    d3 g h k p a b c =
    (g (p+a) * d2 h k (p+a) b c - g p * d2 h k p b c) -
    (g (p+b) * d2 h k (p+b) a c - g p * d2 h k p a c) +
    (g (p+c) * d2 h k (p+c) a b - g p * d2 h k p a b) := by
  unfold d3 d1
  linear_combination -g p * closed2 h k p a b c

set_option maxHeartbeats 2000000 in
lemma closed3 (g h k : P → ℤ) (p a b c d : P) :
    d3 g h k (p+a) b c d - d3 g h k p b c d - (d3 g h k (p+b) a c d - d3 g h k p a c d) +
    (d3 g h k (p+c) a b d - d3 g h k p a b d) - (d3 g h k (p+d) a b c - d3 g h k p a b c) = 0 := by
  simp only [expand3, add_right_comm p a b, add_right_comm p a c, add_right_comm p a d,
    add_right_comm p b c, add_right_comm p b d, add_right_comm p c d]
  abel

end

abbrev P := ℕ × ℕ × ℕ × ℕ
abbrev F := P → ℤ

def T : P := (1,0,0,0)
def X : P := (0,1,0,0)
def Y : P := (0,0,1,0)
def V : P := (0,0,0,1)

def Axis (a : P) := a = T ∨ a = X ∨ a = Y ∨ a = V
def Quiet (f : F) (p : P) : ℕ → Prop
  | 0 => ∀ a, Axis a → d1 f p a = 0
  | n+1 => ∀ a, Axis a → Quiet f (p+a) n

lemma quiet2 (h k : F) (p : P) (e : Quiet h p 0 ∨ Quiet k p 1)
    (a b : P) (ha : Axis a) (hb : Axis b) : d2 h k p a b = 0 := by
  rcases e with e | e
  · simp [d2, e a ha, e b hb]
  · simp [d2, e a ha b hb, e b hb a ha]

lemma quiet3 (g h k : F) (p : P) (e : Quiet g p 0 ∨ Quiet h p 1 ∨ Quiet k p 2)
    (a b c : P) (ha : Axis a) (hb : Axis b) (hc : Axis c) : d3 g h k p a b c = 0 := by
  rcases e with e | e
  · simp [d3, e a ha, e b hb, e c hc]
  · have z (i : P) (hi : Axis i) := quiet2 h k (p+i)
      (e.imp (fun u => u i hi) (fun u => u i hi))
    simp [d3, z a ha b c hb hc, z b hb a c ha hc, z c hc a b ha hb]

def flux (f g h k : F) (a b c p : P) := f p * d3 g h k p a b c

lemma conservation (f g h k : F) (p : P)
    (e : Quiet f p 0 ∨ Quiet g p 1 ∨ Quiet h p 2 ∨ Quiet k p 3) :
    d1 (flux f g h k X Y V) p T - d1 (flux f g h k T Y V) p X +
    d1 (flux f g h k T X V) p Y - d1 (flux f g h k T X Y) p V = 0 := by
  have hz (a b c d : P) (ha : Axis a) (hb : Axis b) (hc : Axis c) (hd : Axis d) :
      d1 (flux f g h k b c d) p a =
      f p * (d3 g h k (p+a) b c d - d3 g h k p b c d) := by
    simp only [flux, d1]
    rcases e with e | e
    · rw [sub_eq_zero.mp (e a ha), mul_sub]
    · have eq := quiet3 g h k (p+a)
        (e.imp (fun u => u a ha) (Or.imp (fun u => u a ha) (fun u => u a ha))) b c d hb hc hd
      rw [eq, mul_sub, mul_zero, mul_zero]
  have ht : Axis T := .inl rfl
  have hx : Axis X := .inr (.inl rfl)
  have hy : Axis Y := .inr (.inr (.inl rfl))
  have hv : Axis V := .inr (.inr (.inr rfl))
  rw [hz T X Y V ht hx hy hv, hz X T Y V hx ht hy hv,
    hz Y T X V hy ht hx hv, hz V T X Y hv ht hx hy,
    ← mul_sub, ← mul_add, ← mul_sub, closed3, mul_zero]

def total (n : ℕ) (L : F) :=
  ∑ t ∈ range n, ∑ x ∈ range n, ∑ y ∈ range n, ∑ z ∈ range n, L (t,x,y,z)

lemma sumT (n : ℕ) (L : F) :
    total n (fun p => d1 L p T) =
    ∑ x ∈ range n, ∑ y ∈ range n, ∑ z ∈ range n, (L (n,x,y,z) - L (0,x,y,z)) := by
  unfold total
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_range_sub (fun i => L (i,x,y,z)) n

lemma sumX (n : ℕ) (L : F) (e : ∀ t y z, L (t,n,y,z) = L (t,0,y,z)) :
    total n (fun p => d1 L p X) = 0 := by
  unfold total
  refine sum_eq_zero fun t _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun z _ => ?_
  exact (sum_range_sub (fun i => L (t,i,y,z)) n).trans (sub_eq_zero.mpr (e t y z))

lemma sumY (n : ℕ) (L : F) (e : ∀ t x z, L (t,x,n,z) = L (t,x,0,z)) :
    total n (fun p => d1 L p Y) = 0 := by
  unfold total
  refine sum_eq_zero fun t _ => sum_eq_zero fun x _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun z _ => ?_
  exact (sum_range_sub (fun i => L (t,x,i,z)) n).trans (sub_eq_zero.mpr (e t x z))

lemma sumV (n : ℕ) (L : F) (e : ∀ t x y, L (t,x,y,n) = L (t,x,y,0)) :
    total n (fun p => d1 L p V) = 0 := by
  unfold total
  refine sum_eq_zero fun t _ => sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  exact (sum_range_sub (fun i => L (t,x,y,i)) n).trans (sub_eq_zero.mpr (e t x y))

def jump (m i : ℕ) : ℤ := if m < i then 1 else 0

lemma jump_diff (m i : ℕ) :
    jump m (i+1) - jump m i = if i = m then 1 else 0 := by
  unfold jump
  split_ifs <;> omega

lemma initial (f g h k : F) (m : ℕ)
    (ef : f (0,m,m,m) = 1)
    (eg : ∀ x y z, g (0,x,y,z) = jump m x)
    (eh : ∀ x y z, h (0,x,y,z) = jump m y)
    (ek : ∀ x y z, k (0,x,y,z) = jump m z)
    (x y z : ℕ) :
    flux f g h k X Y V (0,x,y,z) =
      if x = m then if y = m then if z = m then 1 else 0 else 0 else 0 := by
  simp only [flux, d3, d2, d1, X, Y, V, Prod.mk_add_mk, add_zero, eg, eh, ek,
    sub_self, jump_diff, zero_mul, mul_zero, add_zero, sub_zero]
  split_ifs <;> simp_all

lemma obstruction (f g h k : F) (m n : ℕ) (hm : m < n)
    (ef : f (0,m,m,m) = 1)
    (eg : ∀ x y z, g (0,x,y,z) = jump m x)
    (eh : ∀ x y z, h (0,x,y,z) = jump m y)
    (ek : ∀ x y z, k (0,x,y,z) = jump m z)
    (endf : ∀ x y z, f (n,x,y,z) = 0)
    (side : ∀ t x y z, x = n ∨ x = 0 ∨ y = n ∨ y = 0 ∨ z = n ∨ z = 0 →
      f (t,x,y,z) = 0)
    (hq : ∀ p, Quiet f p 0 ∨ Quiet g p 1 ∨ Quiet h p 2 ∨ Quiet k p 3) : False := by
  have eq : total n (fun p => d1 (flux f g h k X Y V) p T) -
      total n (fun p => d1 (flux f g h k T Y V) p X) +
      total n (fun p => d1 (flux f g h k T X V) p Y) -
      total n (fun p => d1 (flux f g h k T X Y) p V) = 0 := by
    simp only [total, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_eq_zero fun t _ => sum_eq_zero fun x _ => sum_eq_zero fun y _ =>
      sum_eq_zero fun z _ => conservation f g h k (t,x,y,z) (hq _)
  rw [sumT, sumX, sumY, sumV] at eq
  · have et (x y z) : flux f g h k X Y V (n,x,y,z) = 0 := by simp [flux, endf]
    simp [et, initial f g h k m ef eg eh ek, hm] at eq
  all_goals
    intros
    unfold flux
    rw [side _ _ _ _ (by tauto), side _ _ _ _ (by tauto), zero_mul, zero_mul]

abbrev I := unitInterval
abbrev Box := I × I × I × I

def tick (m i : ℕ) : I := Set.projIcc 0 1 zero_le_one ((i : ℝ) / (2 * m))
def mesh (m : ℕ) (p : P) : Box :=
  (tick m p.1, tick m p.2.1, tick m p.2.2.1, tick m p.2.2.2)

lemma tick_zero (m : ℕ) : tick m 0 = 0 := by
  unfold tick
  rw [Nat.cast_zero, zero_div, Set.projIcc_left]
  rfl

lemma tick_end {m : ℕ} (hm : 0 < m) : tick m (2*m) = 1 := by
  unfold tick
  rw [Nat.cast_mul, Nat.cast_ofNat, div_self (by positivity), Set.projIcc_right]
  rfl

lemma tick_half {m : ℕ} (hm : 0 < m) : (tick m m : ℝ) = 1/2 := by
  unfold tick
  rw [Set.coe_projIcc, show (m : ℝ) / (2*m) = 1/2 by field_simp]
  norm_num

lemma tick_pos {m : ℕ} (hm : 0 < m) (i : ℕ) :
    1/2 < (tick m i : ℝ) ↔ m < i := by
  unfold tick
  rw [Set.coe_projIcc, lt_max_iff, lt_min_iff, lt_div_iff₀ (by positivity)]
  norm_num
  rw [show (1:ℝ) / 2 * (2 * m) = m by ring, Nat.cast_lt]

lemma tick_step {m : ℕ} (hm : 0 < m) (i : ℕ) :
    dist (tick m (i+1)) (tick m i) ≤ 1 / (2 * m : ℝ) := by
  apply le_trans ((LipschitzWith.projIcc (show (0:ℝ) ≤ 1 by norm_num)).dist_le_mul _ _)
  rw [Real.dist_eq, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left,
      abs_of_pos (by positivity)]
  simp

lemma mesh_step {m : ℕ} (hm : 0 < m) (p a : P) (ha : Axis a) :
    dist (mesh m (p+a)) (mesh m p) ≤ 1 / (2 * m : ℝ) := by
  rcases p with ⟨t,x,y,z⟩
  rcases ha with rfl|rfl|rfl|rfl <;>
    simp only [mesh, T, X, Y, V, Prod.mk_add_mk, add_zero, Prod.dist_eq, dist_self, max_le_iff] <;>
    exact (by repeat' first | constructor | apply tick_step hm | positivity)

def bit (r : ℝ) : ℤ := if 0 < r then 1 else 0

lemma stable {m : ℕ} (hm : 0 < m) (l : Box → ℝ) (c : Box)
    (δ : ℝ) (hl : ∀ q, dist q c < δ → |l q - l c| < 1/2)
    (hc : 1/2 ≤ |l c|) (n : ℕ) (p : P)
    (hp : dist (mesh m p) c + (n+1 : ℝ) * (1 / (2 * m : ℝ)) < δ) :
    Quiet (fun p => bit (l (mesh m p))) p n := by
  have hbit (q : Box) (hq : dist q c < δ) : bit (l q) = bit (l c) := by
    have hh := abs_lt.mp (hl q hq)
    rcases le_abs.mp hc with h|h <;> unfold bit <;> split_ifs <;> linarith
  induction n generalizing p with
  | zero =>
    intro a ha
    have h := mesh_step hm p a ha
    have ht := dist_triangle (mesh m (p+a)) (mesh m p) c
    simp only [Nat.cast_zero, zero_add, one_mul] at hp
    exact sub_eq_zero.mpr ((hbit _ (by linarith)).trans
      (hbit _ (by linarith [dist_nonneg (x := mesh m (p+a)) (y := mesh m p)])).symm)
  | succ n ih =>
    intro a ha
    apply ih
    push_cast at hp
    linarith [mesh_step hm p a ha, dist_triangle (mesh m (p+a)) (mesh m p) c]

lemma some_large (a b c d : ℝ) (e : a^2 + b^2 + c^2 + d^2 = 1) :
    1/2 ≤ |a| ∨ 1/2 ≤ |b| ∨ 1/2 ≤ |c| ∨ 1/2 ≤ |d| := by
  by_contra! h
  have aux (x : ℝ) (hx : |x| < 1/2) : x^2 < 1/4 := by
    nlinarith [abs_nonneg x, sq_abs x]
  linarith [aux a h.1, aux b h.2.1, aux c h.2.2.1, aux d h.2.2.2]

lemma fine (a b : Box → ℂ) (ha : Continuous a) (hb : Continuous b)
    (he : ∀ q, (a q).re ^ 2 + (a q).im ^ 2 + (b q).re ^ 2 + (b q).im ^ 2 = 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ p,
      Quiet (fun i => bit (-(a (mesh m i)).re)) p 0 ∨
      Quiet (fun i => bit (a (mesh m i)).im) p 1 ∨
      Quiet (fun i => bit (b (mesh m i)).re) p 2 ∨
      Quiet (fun i => bit (b (mesh m i)).im) p 3 := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (ha.prodMk hb)) (1/2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hm' : 0 < m := by exact_mod_cast (lt_trans (by positivity) hm : (0 : ℝ) < m)
  have hstep : 4 * (1 / (2*m : ℝ)) < δ := by
    rw [div_lt_iff₀ hδ] at hm
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨m, hm', fun p => ?_⟩
  let c := mesh m p
  have hc (n : ℕ) (hn : n ≤ 3) :
      dist (mesh m p) c + (n+1 : ℝ) * (1 / (2*m : ℝ)) < δ := by
    rw [show mesh m p = c from rfl, dist_self, zero_add]
    apply lt_of_le_of_lt _ hstep
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : (n : ℝ) ≤ 3 := by exact_mod_cast hn
    linarith
  have hs (q : Box) (hq : dist q c < δ) :
      ‖a q - a c‖ < 1/2 ∧ ‖b q - b c‖ < 1/2 := by
    simpa only [Prod.dist_eq, max_lt_iff, Complex.dist_eq] using h hq
  rcases some_large _ _ _ _ (he c) with e|e|e|e
  · left
    refine stable hm' (fun q => -(a q).re) c δ (fun q hq => ?_) (by simpa using e) _ _ (hc 0 (by decide))
    rw [neg_sub_neg, abs_sub_comm]
    exact
      (Complex.abs_re_le_norm (a q - a c)).trans_lt (hs q hq).1
  · right; left
    exact stable hm' (fun q => (a q).im) c δ (fun q hq =>
      (Complex.abs_im_le_norm (a q - a c)).trans_lt (hs q hq).1) e _ _ (hc 1 (by decide))
  · right; right; left
    exact stable hm' (fun q => (b q).re) c δ (fun q hq =>
      (Complex.abs_re_le_norm (b q - b c)).trans_lt (hs q hq).2) e _ _ (hc 2 (by decide))
  · right; right; right
    exact stable hm' (fun q => (b q).im) c δ (fun q hq =>
      (Complex.abs_im_le_norm (b q - b c)).trans_lt (hs q hq).2) e _ _ (hc 3 (by decide))

lemma entry_cont (L : I → B) (hl : Continuous L) (i j : Fin 2) :
    Continuous (fun t => L t i j) := by
  change Continuous (fun t => (L t : Fin 2 → Fin 2 → Z) i j)
  exact continuous_pi_iff.mp (continuous_pi_iff.mp
    (show Continuous (fun t => (L t : Fin 2 → Fin 2 → Z)) from hl) i) j

lemma joint (l : I → Z) (hl : Continuous l) (v : Box → E) (hv : Continuous v) :
    Continuous (fun q : Box => l q.1 (v q)) := by
  have h : Continuous (fun q : Box => (l q.1).toBCF) :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp (hl.comp continuous_fst)
  exact h.eval hv

lemma outside (l : I → Z) (hl : Continuous l) :
    ∃ R : ℝ, 0 < R ∧ ∀ t v, R ≤ ‖v‖ → ‖l t v‖ < 1 := by
  obtain ⟨s, _, hs, hc⟩ := (isCompact_range hl).finite_cover_balls
    (show (0:ℝ) < 1/2 by norm_num)
  have he : ∀ᶠ v in cocompact E, ∀ g ∈ s, ‖g v‖ < 1/2 := by
    rw [eventually_all_finite hs]
    intro g _
    exact (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty g)).eventually
      (gt_mem_nhds (by norm_num))
  rw [← Metric.cobounded_eq_cocompact] at he
  obtain ⟨r, _, hr⟩ := hasBasis_cobounded_norm.eventually_iff.mp he
  refine ⟨max r 1, by positivity, fun t v hv => ?_⟩
  obtain ⟨g, hg, ht⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_range_self t))
  have h₁ : dist (l t v) (g v) < 1/2 :=
    lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist
      (f := (l t).toBCF) (g := g.toBCF) v) (Metric.mem_ball.mp ht)
  have h₂ := hr (show v ∈ {x : E | r ≤ ‖x‖} from (le_max_left _ _).trans hv) g hg
  linarith [norm_le_norm_sub_add (l t v) (g v), dist_eq_norm (l t v) (g v)]

lemma unit_column (φ : M) (v : E) :
    let a := 1 + φ gen 0 0 v
    let b := φ gen 1 0 v
    a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 := by
  have eq : star (φ gen) * φ gen + star (φ gen) + φ gen = 0 := by
    simpa only [map_add, map_mul, map_star, map_zero] using congrArg φ gen_eq
  have e := congrArg (fun L : B => (L 0 0 v).re) eq
  simp [CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.star_apply,
    Complex.star_def] at e
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
  linarith

def coord (R : ℝ) (x : I) : ℝ := R * (2 * (x : ℝ) - 1)

def cube (R : ℝ) (q : Box) : E :=
  WithLp.toLp 2 ![coord R q.2.1, coord R q.2.2.1, coord R q.2.2.2]

lemma cube_cont (R : ℝ) : Continuous (cube R) := by
  unfold cube
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [coord] <;> fun_prop

lemma center {m : ℕ} (hm : 0 < m) (R : ℝ) :
    cube R (mesh m (0,m,m,m)) = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [cube, mesh, coord, tick_half hm]

lemma sign {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 < R) (i : ℕ) (v : E) :
    bit (scale v * coord R (tick m i)) = jump m i := by
  have hs : 0 < scale v := by unfold scale; positivity
  unfold bit jump coord
  simp only [mul_pos_iff_of_pos_left hs, mul_pos_iff_of_pos_left hR, ← tick_pos hm]
  split_ifs <;> first | rfl | linarith

lemma border {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 < R) (t x y z : ℕ)
    (e : x = 2*m ∨ x = 0 ∨ y = 2*m ∨ y = 0 ∨ z = 2*m ∨ z = 0) :
    R ≤ ‖cube R (mesh m (t,x,y,z))‖ := by
  let v := cube R (mesh m (t,x,y,z))
  have aux (i : Fin 3) (j : ℕ) (h : v i = coord R (tick m j))
      (hj : j = 2*m ∨ j = 0) : R ≤ ‖v‖ := by
    apply le_trans _ (PiLp.norm_apply_le v i)
    rw [h, Real.norm_eq_abs]
    rcases hj with rfl | rfl <;> norm_num [tick_end hm, tick_zero, coord, abs_of_pos hR]
  rcases e with a|a|a|a|a|a
  · exact aux 0 x rfl (.inl a)
  · exact aux 0 x rfl (.inr a)
  · exact aux 1 y rfl (.inl a)
  · exact aux 1 y rfl (.inr a)
  · exact aux 2 z rfl (.inl a)
  · exact aux 2 z rfl (.inr a)

lemma off_bit (z : ℂ) (h : ‖z‖ < 1) : bit (-(1 + z).re) = 0 := by
  have hz := neg_lt_of_abs_lt ((Complex.abs_re_le_norm z).trans_lt h)
  rw [Complex.add_re, Complex.one_re]
  exact if_neg (by linarith)

-- On the initial face the three varying signs cut out exactly one unit of flux.
-- Uniform decay kills the spatial boundary terms throughout the homotopy.
lemma essential (φ : M) (eφ : φ gen = mat U W) : ¬ Homotopic φ 0 := by
  rintro ⟨Φ, hΦ, e₀, e₁⟩
  have h₀ := entry_cont (fun t => Φ t gen) (hΦ gen) 0 0
  have h₁ := entry_cont (fun t => Φ t gen) (hΦ gen) 1 0
  obtain ⟨R, hR, far⟩ := outside _ h₀
  let a : Box → ℂ := fun q => 1 + Φ q.1 gen 0 0 (cube R q)
  let b : Box → ℂ := fun q => Φ q.1 gen 1 0 (cube R q)
  have ha : Continuous a := continuous_const.add (joint _ h₀ _ (cube_cont R))
  have hb : Continuous b := joint _ h₁ _ (cube_cont R)
  obtain ⟨m, hm, hq⟩ := fine a b ha hb (fun q => unit_column (Φ q.1) (cube R q))
  refine obstruction _ _ _ _ m (2*m) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ hq
  · simp only [a, center hm, show (mesh m (0,m,m,m)).1 = 0 from tick_zero m, e₀, eφ]
    change bit (-(1 + u 0).re) = 1
    norm_num [u, scale, bit]
  · intro x y z
    simp only [a, show (mesh m (0,x,y,z)).1 = 0 from tick_zero m, e₀, eφ,
      Complex.add_im, Complex.one_im, zero_add]
    exact sign hm hR x (cube R (mesh m (0,x,y,z)))
  · intro x y z
    simp only [b, show (mesh m (0,x,y,z)).1 = 0 from tick_zero m, e₀, eφ]
    exact sign hm hR y (cube R (mesh m (0,x,y,z)))
  · intro x y z
    simp only [b, show (mesh m (0,x,y,z)).1 = 0 from tick_zero m, e₀, eφ]
    exact sign hm hR z (cube R (mesh m (0,x,y,z)))
  · intro x y z
    simp only [a, show (mesh m (2*m,x,y,z)).1 = 1 from tick_end hm, e₁]
    exact off_bit 0 (by simp)
  · intro t x y z he
    exact off_bit _ (far _ _ (border hm hR t x y z he))

end Column

theorem OMA.solution : type_of% @OMA.S_mo_249251.main := by
  obtain ⟨φ, hφ⟩ := Column.witness
  exact ⟨φ, Column.essential φ hφ⟩
