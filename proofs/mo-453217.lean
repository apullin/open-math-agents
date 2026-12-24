import OMAStatements.S_mo_453217

-- Problem: mo-453217
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory
namespace EquivariantAverage

universe u v w
variable {k : Type u} [CommRing k] {G : Type w} [Group G] [Fintype G]

noncomputable def mean (k : Type u) [CommRing k] {V : Type*} [AddCommGroup V]
    [Module k V] (f : G → V) : V :=
  Ring.inverse (Nat.card G : k) • ∑ g, f g

lemma mean_const {V : Type*} [AddCommGroup V] [Module k V]
    (hu : IsUnit (Nat.card G : k)) (x : V) :
    mean k (fun _ : G => x) = x := by
  rw [mean, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
    ← Nat.card_eq_fintype_card, ← mul_smul, Ring.inverse_mul_cancel _ hu, one_smul]

lemma mean_add (k : Type u) [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
    (f h : G → V) :
    mean k (fun g => f g + h g) = mean k f + mean k h := by
  simp only [mean, Finset.sum_add_distrib, smul_add]

section
variable {C : Type v} [Category.{v} C] [Preadditive C] [Linear k C]
  {X Y Z : C}

def Acts (a : G → (X ⟶ X)) : Prop :=
  a 1 = 𝟙 X ∧ ∀ g h, a (g * h) = a h ≫ a g

def Intertwines (a : G → (X ⟶ X)) (b : G → (Y ⟶ Y)) (f : X ⟶ Y) : Prop :=
  ∀ g, a g ≫ f = f ≫ b g

variable (k) in
lemma mean_comp (f : G → (X ⟶ Y)) (p : Y ⟶ Z) :
    mean k f ≫ p = mean k (fun g => f g ≫ p) := by
  rw [mean, Linear.smul_comp, Preadditive.sum_comp, mean]

variable (k) in
lemma comp_mean (p : X ⟶ Y) (f : G → (Y ⟶ Z)) :
    p ≫ mean k f = mean k (fun g => p ≫ f g) := by
  rw [mean, Linear.comp_smul, Preadditive.comp_sum, mean]

variable {a : G → (X ⟶ X)} {b : G → (Y ⟶ Y)} {c : G → (Z ⟶ Z)}

variable (k) in
lemma mean_equivariant (ha : Acts a) (hb : Acts b) (f : X ⟶ Y) :
    Intertwines a b (mean k (fun g => a g⁻¹ ≫ f ≫ b g)) := by
  intro h
  rw [comp_mean, mean_comp, mean, mean]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, Category.assoc]
  rw [← Category.assoc, ← ha.2, ← hb.2, mul_inv_cancel_left]

lemma mean_fixed (hu : IsUnit (Nat.card G : k)) (hb : Acts b) {f : X ⟶ Y}
    (hf : Intertwines a b f) :
    mean k (fun g => a g⁻¹ ≫ f ≫ b g) = f := by
  convert mean_const hu f using 2
  funext g
  rw [← Category.assoc, hf, Category.assoc, ← hb.2, mul_inv_cancel, hb.1,
    Category.comp_id]

variable (k) in
lemma mean_post
    {p : Y ⟶ Z} (hp : Intertwines b c p) (a : G → (X ⟶ X)) (f : X ⟶ Y) :
    mean k (fun g => a g⁻¹ ≫ f ≫ b g) ≫ p =
      mean k (fun g => a g⁻¹ ≫ (f ≫ p) ≫ c g) := by
  rw [mean_comp]
  unfold Intertwines at hp
  simp only [Category.assoc, hp]

variable (k) in
lemma mean_pre {p : X ⟶ Y} (hp : Intertwines a b p) (c : G → (Z ⟶ Z)) (f : Y ⟶ Z) :
    p ≫ mean k (fun g => b g⁻¹ ≫ f ≫ c g) =
      mean k (fun g => a g⁻¹ ≫ (p ≫ f) ≫ c g) := by
  rw [comp_mean]
  unfold Intertwines at hp
  simp only [← Category.assoc, hp]
end

lemma map_mean {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (p : V →ₗ[k] W) (f : G → V) :
    p (mean k f) = mean k (fun g => p (f g)) := by
  simp only [mean, map_smul, map_sum]

variable (k) in
lemma mean_invariant {V : Type*} [AddCommGroup V] [Module k V]
    [DistribMulAction G V] [SMulCommClass G k V] (x : V) (h : G) :
    h • mean k (fun g : G => g • x) = mean k (fun g : G => g • x) := by
  rw [mean, smul_comm h, Finset.smul_sum]
  simp only [← mul_smul]
  exact congrArg (Ring.inverse (Nat.card G : k) • ·)
    (Equiv.sum_comp (Equiv.mulLeft h) (fun g => g • x))

lemma quotient_equiv {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (p : V →ₗ[k] W) (S : Submodule k V)
    (hker : LinearMap.ker p = S) (hs : Function.Surjective p) :
    ∃ e : (V ⧸ S) ≃ₗ[k] W, ∀ x, e (Submodule.Quotient.mk x) = p x := by
  subst S
  exact ⟨p.quotKerEquivOfSurjective hs, fun _ => rfl⟩

end EquivariantAverage

open EquivariantAverage

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_453217.main := by
  intro k _ G _ _
  refine ⟨fun hu => ⟨?_, ?_⟩, ?_⟩
  · intro C _ _ _ isAct isEquiv isChainMap homotopic eqHomotopic
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro X Y a b p ha hb hp ⟨s, hs⟩
      refine ⟨_, mean_equivariant k hb ha s, ?_⟩
      rw [mean_post k hp, hs]
      exact mean_fixed hu hb (fun g => by simp)
    · rintro X Y a b i ha hb hi ⟨r, hr⟩
      refine ⟨_, mean_equivariant k hb ha r, ?_⟩
      rw [mean_pre k hi, hr]
      exact mean_fixed hu ha (fun g => by simp)
    · rintro P A B a b c p f ha hb hc hp hf ⟨l, hl⟩
      refine ⟨_, mean_equivariant k ha hb l, ?_⟩
      rw [mean_post k hp, hl]
      exact mean_fixed hu hc hf
    · rintro I A B a b c i f ha hb hc hi hf ⟨e, he⟩
      refine ⟨_, mean_equivariant k hc ha e, ?_⟩
      rw [mean_pre k hi, he]
      exact mean_fixed hu ha hf
    · intro X Y a b d e f ha hb hd he hf
      constructor
      · rintro ⟨h, _, hh⟩
        exact ⟨h, hh⟩
      rintro ⟨h, hh⟩
      refine ⟨fun n => mean k (fun g => a (n+1) g⁻¹ ≫ h n ≫ b n g),
        fun n => mean_equivariant k (ha _) (hb _) _, ?_⟩
      intro n
      simp only [sub_zero] at hh ⊢
      rw [mean_pre k (hd _), mean_post k (he _), ← mean_add]
      refine (mean_fixed hu (hb _) (hf (n+1))).symm.trans ?_
      rw [hh n]
      simp only [Preadditive.add_comp, Preadditive.comp_add]
    · intro X Y a b d e f ha hb hd he hf h
      choose t ht using h
      refine ⟨fun n => mean k (fun g => a n g⁻¹ ≫ f n ≫ b n g), ?_,
        fun n => mean_equivariant k (ha _) (hb _) _, fun n => mean k (fun g => t g n), ?_⟩
      · intro n
        rw [mean_post k (he _), mean_pre k (hd _), hf n]
      intro n
      rw [comp_mean, mean_comp, ← mean_add]
      simp_rw [← ht]
      simp only [mean, Finset.sum_sub_distrib, smul_sub]
      congr 1
      exact (mean_const hu _).symm
  · intro X _ _ _ _ d _ hd n I Z B H F
    let K := LinearMap.ker (d (n+1))
    let D := Submodule.comap K.subtype (LinearMap.range (d n))
    let i : Z →ₗ[k] K :=
      { toFun := fun z => ⟨z.1.1, congrArg Subtype.val z.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let p : Z →ₗ[k] F := (D.mkQ.comp i).codRestrict F (by
      intro z g
      refine ⟨i z, rfl, ?_⟩
      apply congrArg Submodule.Quotient.mk
      exact Subtype.ext (z.1.2 g))
    have hker : LinearMap.ker p = B := by
      ext z
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change Submodule.Quotient.mk (p := D) (i z) = 0 ↔
        ∃ y : I n, (d n).restrict (p := I n) (q := I (n+1))
          (fun x hx g => by rw [← hd, hx g]) y = z.1
      rw [Submodule.Quotient.mk_eq_zero]
      change (∃ y, d n y = z.1.1) ↔ _
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨⟨mean k (fun g : G => g • y), mean_invariant k y⟩, Subtype.ext ?_⟩
        change d n (mean k (fun g : G => g • y)) = z.1.1
        rw [map_mean]
        simp_rw [hd, hy, show ∀ g : G, g • z.1.1 = z.1.1 from z.1.2]
        exact mean_const hu _
      · rintro ⟨y, hy⟩
        exact ⟨y.1, congrArg Subtype.val hy⟩
    have hsurj : Function.Surjective p := by
      intro q
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective D q.1
      let t : G → K := fun g =>
        ⟨g • x.1, by rw [LinearMap.mem_ker, hd, LinearMap.mem_ker.mp x.2, smul_zero]⟩
      -- The witness in the definition of a fixed class may depend on g.
      -- Translate its difference from x, which is a boundary.
      have ht : ∀ g, D.mkQ (t g) = q.1 := by
        intro g
        obtain ⟨y, hy, hgy⟩ := q.2 g
        refine Eq.trans ?_ hgy
        apply (Submodule.Quotient.eq D).mpr
        have hxy := (Submodule.Quotient.eq D).mp (hx.trans hy.symm)
        change ∃ a, d n a = x.1 - y.1 at hxy
        obtain ⟨a, ha⟩ := hxy
        refine ⟨g • a, ?_⟩
        change d n (g • a) = g • x.1 - g • y.1
        rw [hd, ha, smul_sub]
      let m := mean k t
      have hm : m.1 ∈ I (n+1) := by
        change K.subtype (mean k t) ∈ I (n+1)
        rw [map_mean]
        exact mean_invariant k x.1
      let z : Z := ⟨⟨m.1, hm⟩, Subtype.ext (LinearMap.mem_ker.mp m.2)⟩
      refine ⟨z, Subtype.ext ?_⟩
      change D.mkQ (mean k t) = q.1
      rw [map_mean]
      simp_rw [ht]
      exact mean_const hu _
    obtain ⟨e, he⟩ := quotient_equiv p B hker hsurj
    exact ⟨e, fun z => congrArg Subtype.val (he z)⟩
  · intro act p
    have fail : ¬ ∀ c : ZMod 2, ∃ x : ZMod 2 × ZMod 2, (∀ g, act g x = x) ∧ p x = c := by
      intro h
      obtain ⟨⟨a, b⟩, hx, hab⟩ := h 1
      have hs : (b, a) = (a, b) := hx (Multiplicative.ofAdd 1)
      have he := congrArg Prod.fst hs
      change b = a at he
      change a + b = 1 at hab
      subst b
      revert hab
      exact (by decide : ∀ x : ZMod 2, x + x = 1 → False) a
    refine ⟨?_, ?_, ?_, fail⟩
    · intro g x
      dsimp [act, p]
      split <;> simp [add_comm]
    · refine ⟨LinearMap.inl _ _ _, ?_⟩
      apply LinearMap.ext
      intro x
      simp [p]
    · rintro ⟨s, hs, he⟩
      apply fail
      intro c
      exact ⟨s c, fun g => hs g c, DFunLike.congr_fun he c⟩
