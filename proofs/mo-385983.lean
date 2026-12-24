import OMAStatements.S_mo_385983

-- Problem: mo-385983
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_385983
namespace SpinProof
noncomputable section

def site (i : Fin 16) : Fin 8 := ⟨i.val / 2, by omega⟩

def toggle (k : Fin 8) (v : Bits8) : Bits8 :=
  fun j => if j = k then !v j else v j

@[simp] lemma toggle_self (k : Fin 8) (v : Bits8) : toggle k v k = !v k := by
  simp [toggle]

@[simp] lemma toggle_twice (k : Fin 8) (v : Bits8) : toggle k (toggle k v) = v := by
  funext j
  by_cases h : j = k <;> simp [toggle, h]

lemma toggle_comm (k l : Fin 8) (v : Bits8) :
    toggle k (toggle l v) = toggle l (toggle k v) := by
  funext j
  simp only [toggle]
  split_ifs <;> rfl

def signAt (k : Fin 8) (v : Bits8) : ℂ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin 8 => j.val < k.val), if v j then (-1 : ℂ) else 1

def phase (i : Fin 16) (b : Bool) : ℂ :=
  if i.val % 2 = 0 then 1 else if b then -Complex.I else Complex.I

def coeff (i : Fin 16) (v : Bits8) : ℂ :=
  signAt (site i) v * phase i (v (site i))

lemma flip_parity (k : Fin 8) (v : Bits8) :
    bitParity (toggle k v) = !bitParity v := by
  let S := fun u : Bits8 => Finset.univ.filter fun j => u j = true
  have he : (S (toggle k v)).erase k = (S v).erase k := by
    ext j
    by_cases h : j = k <;> simp [S, toggle, h]
  have hc := congrArg Finset.card he
  rw [Finset.card_erase_eq_ite, Finset.card_erase_eq_ite] at hc
  change ((S (toggle k v)).card % 2 == 1) = !((S v).card % 2 == 1)
  have h1 : k ∈ S (toggle k v) ↔ v k = false := by simp [S]
  have h2 : k ∈ S v ↔ v k = true := by simp [S]
  have hp := fun u (h : k ∈ S u) => Finset.card_pos.mpr ⟨k,h⟩
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  cases hv : v k
  · have h := hp _ (h1.mpr hv)
    simp [h1,h2,hv] at hc
    omega
  · have h := hp _ (h2.mpr hv)
    simp [h1,h2,hv] at hc
    omega

abbrev EvenWords := {u : Bits8 // bitParity u = false}

lemma even_card : Fintype.card EvenWords = 128 := by
  let p : Bits8 → Prop := fun u => bitParity u = false
  let e : {u // p u} ≃ {u // ¬p u} :=
    { toFun := fun u => ⟨toggle 0 u.1, by simp [p, flip_parity, show bitParity u.val = false from u.2]⟩
      invFun := fun u => ⟨toggle 0 u.1, by
        have hu : bitParity u.val ≠ false := u.2
        simp [p, flip_parity, hu]⟩
      left_inv := fun u => Subtype.ext (toggle_twice _ _)
      right_inv := fun u => Subtype.ext (toggle_twice _ _) }
  have hc := Fintype.card_congr e
  rw [Fintype.card_subtype_compl] at hc
  have ht : Fintype.card Bits8 = 256 := by simp [Bits8, Fintype.card_fun]
  change Fintype.card {u // p u} = 128
  omega

lemma plus_dim : Module.finrank ℂ spinPlus = 128 := by
  let e : spinPlus ≃ₗ[ℂ] (EvenWords → ℂ) :=
    { toFun := fun f v => f.val v.val
      invFun := fun f => ⟨fun v => if h : bitParity v = false then f ⟨v,h⟩ else 0,
        fun v hv => by simp [hv]⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext v
        change (if h : bitParity v = false then f.val v else 0) = f.val v
        split
        · rfl
        · exact (f.property v (by simp_all)).symm
      right_inv := by
        intro f
        funext v
        exact dif_pos v.property
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi, even_card]

-- Each column has one possible nonzero entry, at the flipped word.
lemma entry (i : Fin 16) (u v : Bits8) :
    gamma16 i u v = if u = toggle (site i) v then coeff i v else 0 := by
  have he : u = toggle (site i) v ↔
      (∀ j, j ≠ site i → u j = v j) ∧ u (site i) = !v (site i) := by
    constructor
    · rintro rfl
      exact ⟨fun j hj => by simp [toggle, hj], toggle_self _ _⟩
    · rintro ⟨h, h'⟩
      funext j
      by_cases hj : j = site i
      · subst j
        simpa using h'
      · simp [toggle, hj, h j hj]
  simp only [he, ite_and]
  change (if ∀ j, j ≠ site i → u j = v j then
    if i.val % 2 = 0 then if u (site i) = !v (site i) then signAt (site i) v else 0
    else if u (site i) = !v (site i) then signAt (site i) v *
      (if v (site i) then -Complex.I else Complex.I) else 0
    else 0) = _
  unfold coeff phase
  by_cases h : i.val % 2 = 0 <;> simp [h]

lemma product_entry (i j : Fin 16) (u v : Bits8) :
    (gamma16 i * gamma16 j) u v =
    if u = toggle (site i) (toggle (site j) v) then
      coeff i (toggle (site j) v) * coeff j v else 0 := by
  simp [Matrix.mul_apply, entry, mul_ite, ite_mul]

lemma sign_toggle (k l : Fin 8) (v : Bits8) :
    signAt k (toggle l v) = if l < k then -signAt k v else signAt k v := by
  let S := Finset.univ.filter (fun j : Fin 8 => j.val < k.val)
  let f := fun (u : Bits8) (j : Fin 8) => if u j then (-1 : ℂ) else 1
  change (∏ j ∈ S, f (toggle l v) j) = if l < k then -(∏ j ∈ S, f v j) else ∏ j ∈ S, f v j
  split
  next h =>
    have hl : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [← S.prod_erase_mul _ hl, ← S.prod_erase_mul (f v) hl]
    have he : (∏ j ∈ S.erase l, f (toggle l v) j) = ∏ j ∈ S.erase l, f v j :=
      Finset.prod_congr rfl fun j hj => by simp [f, toggle, (Finset.mem_erase.mp hj).1]
    rw [he]
    cases hv : v l <;> simp [f, hv]
  next h =>
    apply Finset.prod_congr rfl
    intro j hj
    have hn : j ≠ l := fun e => h (e ▸ (show j < k from (Finset.mem_filter.mp hj).2))
    simp [f, toggle, hn]

lemma sign_sq (k : Fin 8) (v : Bits8) : signAt k v * signAt k v = 1 := by
  unfold signAt
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by cases h : v j <;> simp

-- Distinct sites use the prefix sign; the same site uses the complex phase.
lemma coeff_mul (i j : Fin 16) (v : Bits8) :
    coeff i (toggle (site j) v) * coeff j v + coeff j (toggle (site i) v) * coeff i v =
      if i = j then 2 else 0 := by
  unfold coeff
  rw [sign_toggle, sign_toggle]
  rcases lt_trichotomy (site i) (site j) with h|h|h
  · simp [toggle, h, h.not_gt, h.ne, h.ne', show i ≠ j by exact ne_of_apply_ne site h.ne]
    <;> ring
  · rw [h]
    simp only [lt_self_iff_false, if_false, toggle_self, mul_mul_mul_comm (signAt _ _) _ (signAt _ _),
      sign_sq, one_mul]
    have hs : i.val / 2 = j.val / 2 := congrArg Fin.val h
    by_cases he : i = j
    · subst i
      cases hv : v (site j) <;> by_cases hj : j.val % 2 = 0 <;>
        simp [phase, hj, Complex.I_mul_I] <;> norm_num
    · rw [if_neg he]
      have hd : i.val % 2 ≠ j.val % 2 := by omega
      cases hv : v (site j) <;> by_cases hi : i.val % 2 = 0 <;>
        by_cases hj : j.val % 2 = 0 <;> first | omega | simp [phase, hi, hj]
  · simp [toggle, h, h.not_gt, h.ne, h.ne', show i ≠ j by exact ne_of_apply_ne site h.ne']
    <;> ring

lemma clifford (i j : Fin 16) :
    gamma16 i * gamma16 j + gamma16 j * gamma16 i =
      (2 * if i = j then (1 : ℂ) else 0) • (1 : Matrix Bits8 Bits8 ℂ) := by
  ext u v
  rw [Matrix.add_apply, product_entry, product_entry, toggle_comm (site j), ite_add_ite,
    coeff_mul, add_zero, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp [mul_ite]
  · simp [h]

lemma star_coeff (i : Fin 16) (v : Bits8) :
    star (coeff i (toggle (site i) v)) = coeff i v := by
  have hs : star (signAt (site i) v) = signAt (site i) v := by
    unfold signAt
    rw [Complex.star_def, map_prod]
    exact Finset.prod_congr rfl fun j _ => by cases h : v j <;> simp
  unfold coeff
  rw [sign_toggle, if_neg (lt_irrefl _), toggle_self, star_mul, hs, mul_comm]
  cases hv : v (site i) <;> by_cases h : i.val % 2 = 0 <;> simp [phase, h, Complex.star_def]

lemma star_gamma (i : Fin 16) : (gamma16 i).conjTranspose = gamma16 i := by
  ext u v
  rw [Matrix.conjTranspose_apply, entry, entry]
  by_cases h : u = toggle (site i) v
  · subst u
    simp [star_coeff]
  · have h' : v ≠ toggle (site i) u := by
      intro e
      apply h
      rw [e, toggle_twice]
    simp [h, h']

lemma star_biv (i j : Fin 16) : (biv16 i j).conjTranspose = -biv16 i j := by
  simp [biv16, Matrix.conjTranspose_smul, star_gamma, ← smul_neg, neg_sub]

lemma product_plus (i j : Fin 16) (ψ : Bits8 → ℂ) (hψ : ψ ∈ spinPlus) :
    (gamma16 i * gamma16 j).mulVec ψ ∈ spinPlus := by
  intro u hu
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro v _
  change (gamma16 i * gamma16 j) u v * ψ v = 0
  rw [product_entry]
  split
  next e =>
    rw [e, flip_parity, flip_parity, Bool.not_not] at hu
    rw [hψ v hu, mul_zero]
  next => rw [zero_mul]

lemma biv_plus (i j : Fin 16) (ψ : Bits8 → ℂ) :
    (ψ ∈ spinPlus → (biv16 i j).mulVec ψ ∈ spinPlus) := by
  intro h
  rw [biv16, Matrix.smul_mulVec, Matrix.sub_mulVec]
  exact spinPlus.smul_mem _ (spinPlus.sub_mem (product_plus i j ψ h) (product_plus j i ψ h))

local instance : LieRing (Matrix Bits8 Bits8 ℂ) := LieRing.ofAssociativeRing

def delta (i j : Fin 16) : ℂ := if i = j then 1 else 0

-- Commute a product past a generator using two anticommutators.
lemma product_lie (i j k : Fin 16) :
    ⁅gamma16 i * gamma16 j, gamma16 k⁆ =
      (2 * delta j k) • gamma16 i - (2 * delta i k) • gamma16 j := by
  calc
    _ = gamma16 i * (gamma16 j * gamma16 k + gamma16 k * gamma16 j) -
        (gamma16 i * gamma16 k + gamma16 k * gamma16 i) * gamma16 j := by
      rw [Ring.lie_def, mul_add, add_mul, mul_assoc, mul_assoc, mul_assoc]
      abel
    _ = _ := by rw [clifford, clifford, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]; rfl

lemma biv_gamma (i j k : Fin 16) :
    ⁅biv16 i j, gamma16 k⁆ = delta j k • gamma16 i - delta i k • gamma16 j := by
  unfold biv16
  rw [smul_lie, sub_lie, product_lie, product_lie]
  module

lemma biv_lie (i j : Fin 16) : biv16 i j = ((1 : ℂ) / 4) • ⁅gamma16 i, gamma16 j⁆ := rfl

lemma biv_skew (i j : Fin 16) : biv16 j i = -biv16 i j := by
  simp only [biv16, ← smul_neg, neg_sub]

lemma biv_comm (i j k l : Fin 16) :
    (biv16 i j * biv16 k l - biv16 k l * biv16 i j =
      (if j = k then (1 : ℂ) else 0) • biv16 i l -
      (if j = l then (1 : ℂ) else 0) • biv16 i k -
      (if i = k then (1 : ℂ) else 0) • biv16 j l +
      (if i = l then (1 : ℂ) else 0) • biv16 j k) := by
  rw [← Ring.lie_def, biv_lie k l, lie_smul, leibniz_lie, biv_gamma, biv_gamma,
    sub_lie, lie_sub, smul_lie, smul_lie, lie_smul, lie_smul,
    ← lie_skew (gamma16 k) (gamma16 i), ← lie_skew (gamma16 k) (gamma16 j)]
  simp only [biv_lie, delta]
  module

lemma bracket_skew (ψ φ : Bits8 → ℂ) : (sBracket ψ φ).transpose = -sBracket ψ φ := by
  ext i j
  change spinDot ψ ((biv16 j i).mulVec φ) = -spinDot ψ ((biv16 i j).mulVec φ)
  rw [biv_skew, Matrix.neg_mulVec]
  simp [spinDot, Finset.sum_neg_distrib]

def word (b : Bool) : Bits8 := fun _ => b

-- Two toggles cannot change all eight coordinates.
lemma far (k l : Fin 8) : word false ≠ toggle k (toggle l (word true)) := by
  have h : ({k,l} : Finset (Fin 8)).card < (Finset.univ : Finset (Fin 8)).card := by
    have h' := Finset.card_insert_le k ({l} : Finset (Fin 8))
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at *
    omega
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  intro he
  have e := congrFun he m
  simp [word, toggle, hm.1, hm.2] at e

def ket (b : Bool) : Bits8 → ℂ := Pi.single (word b) 1

lemma ket_plus (b : Bool) : ket b ∈ spinPlus := by
  intro u hu
  have hn : u ≠ word b := by
    rintro rfl
    cases b <;> simp [bitParity, word] at hu
  simp [ket, Pi.single_apply, hn]

lemma dot_ket (b : Bool) (f : Bits8 → ℂ) : spinDot (ket b) f = f (word b) := by
  simp [ket, spinDot, Pi.single_apply, apply_ite star, ite_mul]

lemma zero_bracket : sBracket (ket false) (ket true) = 0 := by
  ext i j
  change spinDot (ket false) ((biv16 i j).mulVec (ket true)) = 0
  rw [dot_ket, ket, Matrix.mulVec_single_one]
  change biv16 i j (word false) (word true) = 0
  simp [biv16, Matrix.smul_apply, product_entry, far]

lemma spin_plane : (∃ s1 s2 : Bits8 → ℂ,
      s1 ∈ spinPlus ∧ s2 ∈ spinPlus ∧
      spinDot s1 s1 = 1 ∧ spinDot s2 s2 = 1 ∧ spinDot s1 s2 = 0 ∧
      ¬ ∃ C : ℂ, C ≠ 0 ∧ eviiiR4 s1 s2 s1 s2 = C * (spinDot s1 s1 * spinDot s2 s2 - spinDot s1 s2 * spinDot s2 s1)) := by
  have hn : word false ≠ word true := by
    intro h
    exact Bool.false_ne_true (congrFun h 0)
  have h1 (b : Bool) : spinDot (ket b) (ket b) = 1 := by
    rw [dot_ket]
    simp [ket]
  have h2 : spinDot (ket false) (ket true) = 0 := by
    rw [dot_ket]
    simp [ket, Pi.single_apply, hn]
  refine ⟨ket false, ket true, ket_plus _, ket_plus _, h1 _, h1 _, h2, ?_⟩
  rintro ⟨C, hC, he⟩
  simp [eviiiR4, zero_bracket, soInner, h1, h2] at he
  exact hC he.symm

lemma curvature : (∀ (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
      (ip : L →ₗ[R] L →ₗ[R] R)
      (_ : ∀ x y z : L, ip ⁅x, y⁆ z + ip y ⁅x, z⁆ = 0)
      (_ : ∀ x y : L, ip x y = ip y x)
      (u v w x : L),
      ip ⁅u, v⁆ ⁅w, x⁆ = -ip ⁅v, u⁆ ⁅w, x⁆ ∧
      ip ⁅u, v⁆ ⁅w, x⁆ = ip ⁅w, x⁆ ⁅u, v⁆ ∧
      ip ⁅u, v⁆ ⁅w, x⁆ + ip ⁅v, w⁆ ⁅u, x⁆ + ip ⁅w, u⁆ ⁅v, x⁆ = 0) := by
  intro R _ L _ _ ip inv symm u v w x
  refine ⟨?_, symm _ _, ?_⟩
  · rw [← lie_skew u v, map_neg, LinearMap.neg_apply]
  · have h := congrArg (fun a => ip a x) (lie_jacobi u v w)
    simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at h
    rw [add_eq_zero_iff_eq_neg.mp (inv w ⁅u,v⁆ x)] at h
    rw [add_eq_zero_iff_eq_neg.mp (inv u ⁅v,w⁆ x),
        add_eq_zero_iff_eq_neg.mp (inv v ⁅w,u⁆ x)] at h
    linear_combination -h

-- Compare a plane through the omitted coordinate with a plane in the other factor.
lemma prod_curvature : (∀ n : ℕ, 2 ≤ n →
      ∃ (R4 : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ),
        (∀ u v w x, R4 u v w x =
          (∑ a : Fin n, u a.succ * w a.succ) * (∑ b : Fin n, v b.succ * x b.succ) -
          (∑ a : Fin n, u a.succ * x a.succ) * (∑ b : Fin n, v b.succ * w b.succ)) ∧
        (∀ u v w x, u 0 = 0 → v 0 = 0 → w 0 = 0 → x 0 = 0 →
          R4 u v w x = (∑ a : Fin (n + 1), u a * w a) * (∑ b : Fin (n + 1), v b * x b) -
            (∑ a : Fin (n + 1), u a * x a) * (∑ b : Fin (n + 1), v b * w b)) ∧
        (¬ ∃ C : ℝ, ∀ u v w x,
          R4 u v w x = C * ((∑ a : Fin (n + 1), u a * w a) * (∑ b : Fin (n + 1), v b * x b) -
            (∑ a : Fin (n + 1), u a * x a) * (∑ b : Fin (n + 1), v b * w b)))) := by
  intro n hn
  refine ⟨fun u v w x =>
    (∑ a : Fin n, u a.succ * w a.succ) * (∑ b : Fin n, v b.succ * x b.succ) -
    (∑ a : Fin n, u a.succ * x a.succ) * (∑ b : Fin n, v b.succ * w b.succ),
    fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro u v w x hu hv _ _
    simp [Fin.sum_univ_succ, hu, hv]
  · rintro ⟨C,h⟩
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i,j]
    let e := fun k : Fin (n+1) => (Pi.single k 1 : Fin (n+1) → ℝ)
    have h0 := h (e 0) (e i.succ) (e 0) (e i.succ)
    have h1 := h (e i.succ) (e j.succ) (e i.succ) (e j.succ)
    simp [e, Pi.single_apply, ite_mul, hij, Ne.symm hij] at h0 h1
    linarith

lemma rank_bound : (∀ g : SimonsGroup, ¬ (sphereDim g = 64 ∧ groupRank g ≤ 8)) := by
  intro g
  cases g <;> simp only [sphereDim.eq_def, groupRank.eq_def] <;> omega

end
end SpinProof

open SpinProof

theorem OMA.solution : type_of% @OMA.S_mo_385983.main := by
  intro i j k l ψ φ
  exact ⟨by decide, curvature, plus_dim, biv_plus i j ψ, biv_comm i j k l,
    star_biv i j, bracket_skew ψ φ, spin_plane, prod_curvature, rank_bound⟩
