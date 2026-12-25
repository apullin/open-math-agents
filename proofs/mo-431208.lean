import OMAStatements.S_mo_431208

-- Problem: mo-431208
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_431208

namespace FourierTail

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  {x d : Module.End k V}

lemma lower (h : Supported x d) {u : V} (hu : x u = 0) (n : ℕ) :
    x ((d ^ (n + 1)) u) = (-(↑(n + 1 : ℕ) : k)) • (d ^ n) u := by
  have step (w : V) : x (d w) = d (x w) - w := by
    have e := DFunLike.congr_fun h.1 w
    change d (x w) - x (d w) = w at e
    exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp e).symm)
  induction n with
  | zero => simp [step, hu]
  | succ n ih =>
    rw [pow_succ' d (n + 1), Module.End.mul_apply, step, ih, map_smul,
      ← Module.End.mul_apply, ← pow_succ']
    rw [Nat.cast_add (n + 1) 1, Nat.cast_one, neg_add, add_smul, neg_one_smul, sub_eq_add_neg]

variable [CharZero k]

lemma pow_mem (S : Submodule k V) (hd : ∀ v ∈ S, d v ∈ S)
    {u : V} (hu : u ∈ S) (n : ℕ) : (d ^ n) u ∈ S := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hd _ ih

-- A tail has a primitive in any submodule containing its next term.
lemma primitive (h : Supported x d) {u : V} (hu : x u = 0)
    (T : Submodule k V) (n : ℕ) (ht : (d ^ (n + 1)) u ∈ T) :
    (d ^ n) u ∈ T.map x := by
  let c : k := -(↑(n + 1 : ℕ) : k)
  have hc : c ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  refine ⟨c⁻¹ • (d ^ (n + 1)) u, T.smul_mem _ ht, ?_⟩
  rw [map_smul, lower h hu, inv_smul_smul₀ hc]

-- Induct on the nilpotence bound, lifting x v in the smaller target x(S ∩ T).
lemma generate (h : Supported x d) (S : Submodule k V)
    (hx : ∀ v ∈ S, x v ∈ S) (hd : ∀ v ∈ S, d v ∈ S)
    (T : Submodule k V) (ht : ∀ u ∈ S, x u = 0 → ∀ n : ℕ, (d ^ n) u ∈ T) :
    S ≤ T := by
  intro v hv
  obtain ⟨n, hn⟩ := h.2 v
  induction n generalizing v T with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hn
    exact hn ▸ T.zero_mem
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at hn
    have lift : x v ∈ (S ⊓ T).map x := by
      apply ih _ _ (hx v hv) hn
      intro u hu hz m
      apply primitive h hz
      exact ⟨pow_mem S hd hu _, ht u hu hz _⟩
    obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp lift
    have hz : x (v - w) = 0 := by rw [map_sub, he, sub_self]
    have hm := ht (v - w) (S.sub_mem hv hw.1) hz 0
    rw [pow_zero, Module.End.one_apply] at hm
    simpa using T.add_mem hm hw.2

lemma onto (h : Supported x d) (S : Submodule k V)
    (hx : ∀ v ∈ S, x v ∈ S) (hd : ∀ v ∈ S, d v ∈ S) :
    S ≤ S.map x := by
  apply generate h S hx hd
  intro u hu hz n
  exact primitive h hz S n (pow_mem S hd hu _)

lemma diagonal (h : Supported x d) {u : V} (hu : x u = 0) (n : ℕ) :
    (x ^ n) ((d ^ n) u) = 0 → u = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x, Module.End.mul_apply, lower h hu, map_smul]
    intro he
    exact ih ((smul_eq_zero.mp he).resolve_left
      (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))))

lemma above (h : Supported x d) {u : V} (hu : x u = 0) (n m : ℕ) (hm : m < n) :
    (x ^ n) ((d ^ m) u) = 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [pow_succ x, Module.End.mul_apply, hu]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ x, Module.End.mul_apply, lower h hu, map_smul, ih n (by omega), smul_zero]

noncomputable def expand (x d : Module.End k V) : (ℕ →₀ LinearMap.ker x) →ₗ[k] V :=
  Finsupp.lsum k fun n : ℕ => (d ^ n).comp (LinearMap.ker x).subtype

lemma expand_single (n : ℕ) (u : LinearMap.ker x) :
    expand x d (Finsupp.single n u) = (d ^ n) u.1 := by
  rw [expand, Finsupp.lsum_single]
  rfl

lemma expand_bijective (h : Supported x d) : Function.Bijective (expand x d) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have hs := Finsupp.support_nonempty_iff.mpr hne
    let n := a.support.max' hs
    have hn : n ∈ a.support := Finset.max'_mem _ _
    change ∑ i ∈ a.support, (d ^ i) (a i).1 = 0 at ha
    have e := congrArg (fun v => (x ^ n) v) ha
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem n hn] at e
    · exact Finsupp.mem_support_iff.mp hn
        (Subtype.ext (diagonal h (a n).property n e))
    · intro i hi hne'
      exact above h (a i).property n i (lt_of_le_of_ne (Finset.le_max' _ _ hi) hne')
  · have full : (⊤ : Submodule k V) ≤ LinearMap.range (expand x d) := by
      apply generate h _ (by simp) (by simp)
      intro u _ hu n
      exact ⟨Finsupp.single n ⟨u, hu⟩, expand_single n _⟩
    intro v
    exact full (trivial : v ∈ (⊤ : Submodule k V))

lemma common_zero {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset R) (h : ∀ r ∈ s, ∀ m : M, ∃ n : ℕ, r ^ n • m = 0)
    (hne : ∃ m : M, m ≠ 0) : ∃ m : M, m ≠ 0 ∧ ∀ r ∈ s, r • m = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨m, hm⟩ := hne
    exact ⟨m, hm, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨m, hm, hs⟩ := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    have ha := h a (Finset.mem_insert_self _ _) m
    have he := Nat.find_spec ha
    cases en : Nat.find ha with
    | zero => simp [en, hm] at he
    | succ n =>
      refine ⟨a ^ n • m, Nat.find_min ha (by omega : n < Nat.find ha), ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · rwa [en, pow_succ', mul_smul] at he
      · rw [smul_comm, hs r hr, smul_zero]

end FourierTail

open FourierTail

theorem OMA.solution : type_of% @OMA.S_mo_431208.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ _ V _ _ x d h
    constructor
    · intro v
      obtain ⟨w, _, hw⟩ := Submodule.mem_map.mp
        (onto h ⊤ (by simp) (by simp) (trivial : v ∈ (⊤ : Submodule k V)))
      exact ⟨w, hw⟩
    · refine ⟨LinearEquiv.ofBijective (expand x d) (expand_bijective h), ?_⟩
      exact fun n u => expand_single n u
  · intro k _ _ U V W _ _ _ _ _ _ xU dU xV dV xW dW hU hV _ f g fx fd gx gd _
    constructor
    · intro exactAtV v hv hgv
      obtain ⟨u, rfl⟩ := exactAtV v hgv
      have lift := onto hU (LinearMap.ker f)
        (fun w hw => LinearMap.mem_ker.mpr (by rw [fx, LinearMap.mem_ker.mp hw, map_zero]))
        (fun w hw => LinearMap.mem_ker.mpr (by rw [fd, LinearMap.mem_ker.mp hw, map_zero]))
      obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp
        (lift (LinearMap.mem_ker.mpr ((fx u).trans hv)))
      exact ⟨u - w, by rw [map_sub, he, sub_self],
        by rw [map_sub, LinearMap.mem_ker.mp hw, sub_zero]⟩
    · intro onKernels v hv
      have incl : LinearMap.ker g ≤ LinearMap.range f := by
        apply generate hV _
          (fun w hw => LinearMap.mem_ker.mpr (by rw [gx, LinearMap.mem_ker.mp hw, map_zero]))
          (fun w hw => LinearMap.mem_ker.mpr (by rw [gd, LinearMap.mem_ker.mp hw, map_zero]))
        intro w hw hz n
        obtain ⟨u, _, hu⟩ := onKernels w hz (LinearMap.mem_ker.mp hw)
        apply pow_mem (LinearMap.range f) _ (show w ∈ LinearMap.range f from ⟨u, hu⟩)
        rintro _ ⟨a, rfl⟩
        exact ⟨dU a, fd a⟩
      exact incl (LinearMap.mem_ker.mpr hv)
  · intro R M _ _ _ s h hne
    obtain ⟨m, hm, hs⟩ := common_zero s h hne
    refine ⟨m, hm, ?_⟩
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r hr => exact hs r hr
    | zero => exact zero_smul R m
    | add a b _ _ ha hb => rw [add_smul, ha, hb, add_zero]
    | smul a b _ hb => rw [smul_eq_mul, mul_smul, hb, smul_zero]
