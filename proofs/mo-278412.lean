import OMAStatements.S_mo_278412

-- Problem: mo-278412
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_278412 Function Set
namespace SlideProof
noncomputable section
variable {n : ℕ}

lemma prim_reduce {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec (FreeGroup.reduce (α := α)) := by
  let step (x : α × Bool) (s : Words α) : Words α :=
    List.casesOn s [x] fun y t =>
      if x.1 = y.1 ∧ x.2 = !y.2 then t else x :: y :: t
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    refine Primrec.list_casesOn (h := fun p q : (α × Bool) × Words α =>
      if p.1.1 = q.1.1 ∧ p.1.2 = !q.1.2 then q.2 else p.1 :: q.1 :: q.2)
      Primrec.snd (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) ?_
    apply Primrec₂.mk
    have hx : Primrec (fun p : ((α × Bool) × Words α) × ((α × Bool) × Words α) =>
        p.1.1) := Primrec.fst.comp Primrec.fst
    have hy : Primrec (fun p : ((α × Bool) × Words α) × ((α × Bool) × Words α) =>
        p.2.1) := Primrec.fst.comp Primrec.snd
    exact Primrec.ite ((Primrec.eq.comp (Primrec.fst.comp hx) (Primrec.fst.comp hy)).and
      (Primrec.eq.comp (Primrec.snd.comp hx)
        ((Primrec.dom_bool Bool.not).comp (Primrec.snd.comp hy))))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp hx (Primrec.list_cons.comp hy (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_rec (h := fun (_ : Words α) (p : (α × Bool) × Words α × Words α) => step p.1 p.2.2)
    Primrec.id (Primrec.const []) (Primrec₂.mk
      (hs.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

lemma ambient (n : ℕ) : ComputablePred (ambientWord n) := by
  have h {α : Type} [Primcodable α] [DecidableEq α] :
      PrimrecPred (fun w : Words α => FreeGroup.mk w = 1) := by
    refine (Primrec.eq.comp prim_reduce (Primrec.const [])).of_eq fun w => ?_
    rw [← FreeGroup.toWord_injective.eq_iff, FreeGroup.toWord_mk, FreeGroup.toWord_one]
  exact ((h.comp Primrec.fst).and (h.comp Primrec.snd)).computablePred.of_eq
    (fun _ => (Prod.mk.injEq ..).symm.to_iff)

lemma null_induction (R : Set (Old n)) (P : Old n → Prop)
    (one : P 1) (mul : ∀ a b, P a → P b → P (a * b))
    (inv : ∀ a, P a → P a⁻¹)
    (conj : ∀ a b, P b → P (a * b * a⁻¹))
    (rel : ∀ a ∈ R, P a) {w} (hw : PresentedGroup.mk R w = 1) : P w := by
  let N : Subgroup (Old n) :=
    { carrier := {x | P x}
      one_mem' := one
      mul_mem' := fun {x y} => mul x y
      inv_mem' := fun {x} => inv x }
  haveI : N.Normal := ⟨fun b hb a => conj a b hb⟩
  exact Subgroup.normalClosure_le_normal (N := N) (s := R) (fun a ha => rel a ha)
    (PresentedGroup.mk_eq_one_iff.mp hw)

lemma project_old (R : Set (Old n)) (x : Old n) :
    project R (old x) = PresentedGroup.mk R x := by
  have h : (project R).comp old = PresentedGroup.mk R := by
    apply FreeGroup.ext_hom
    intro i
    simp [old, project, PresentedGroup.of]
  exact DFunLike.congr_fun h x

lemma proj_letter (R : Set (Old n)) : project R letter = 1 := by
  simp [project, letter]

lemma diag_mem (R : Set (Old n)) (w : Old n) : (old w, w) ∈ stabilizer R := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact (stabilizer R).one_mem
  | of i => exact Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
  | inv_of i h => rw [map_inv]; exact (stabilizer R).inv_mem h
  | mul x y hx hy => rw [map_mul]; exact (stabilizer R).mul_mem hx hy

lemma in_equalizer (R : Set (Old n)) (g : Gamma n) (hg : g ∈ stabilizer R) :
    project R g.1 = PresentedGroup.mk R g.2 := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    rcases h with ((h | ⟨i, rfl⟩) | ⟨r, hr, rfl⟩)
    · change g = (letter, 1) at h
      rw [h]
      exact (proj_letter R).trans (map_one _).symm
    · exact project_old R _
    · simp [project_old, PresentedGroup.one_of_mem hr]
  | one => simp
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx => simp [hx]

lemma lift_pair (R : Set (Old n)) (x : Wide n) : ∃ y, (x,y) ∈ stabilizer R := by
  induction x using FreeGroup.induction_on with
  | C1 => exact ⟨1, (stabilizer R).one_mem⟩
  | of i =>
    cases i with
    | none => exact ⟨1, Subgroup.subset_closure (Or.inl (Or.inl rfl))⟩
    | some i => exact ⟨_, diag_mem R (FreeGroup.of i)⟩
  | inv_of i h =>
    obtain ⟨y, hy⟩ := h
    exact ⟨y⁻¹, (stabilizer R).inv_mem hy⟩
  | mul a b ha hb =>
    obtain ⟨y, hy⟩ := ha
    obtain ⟨z, hz⟩ := hb
    exact ⟨y * z, (stabilizer R).mul_mem hy hz⟩

lemma right_mem (R : Set (Old n)) (w : Old n) (hw : PresentedGroup.mk R w = 1) :
    (1,w) ∈ stabilizer R := by
  refine null_induction R (fun z => (1,z) ∈ stabilizer R)
    (stabilizer R).one_mem ?_ ?_ ?_ ?_ hw
  · intro a b ha hb
    simpa using (stabilizer R).mul_mem ha hb
  · intro a ha
    simpa using (stabilizer R).inv_mem ha
  · intro a b hb
    have ha := diag_mem R a
    simpa using (stabilizer R).mul_mem ((stabilizer R).mul_mem ha hb)
      ((stabilizer R).inv_mem ha)
  · intro r hr
    have h : (old r, 1) ∈ stabilizer R := Subgroup.subset_closure (Or.inr ⟨r,hr,rfl⟩)
    simpa using (stabilizer R).mul_mem ((stabilizer R).inv_mem h) (diag_mem R r)

lemma stab_iff (R : Set (Old n)) (g : Gamma n) :
    g ∈ stabilizer R ↔ project R g.1 = PresentedGroup.mk R g.2 := by
  refine ⟨in_equalizer R g, ?_⟩
  rintro h
  obtain ⟨x,b⟩ := g
  obtain ⟨y, hy⟩ := lift_pair R x
  have he : PresentedGroup.mk R y = PresentedGroup.mk R b :=
    (in_equalizer R _ hy).symm.trans h
  have hn := right_mem R (y⁻¹ * b) (by rw [map_mul, map_inv, he, inv_mul_cancel])
  simpa using (stabilizer R).mul_mem hy hn

lemma sub_old (l r w : Old n) : subLetter l r (old w) = old w := by
  have h : (subLetter l r).comp old = old := by
    apply FreeGroup.ext_hom
    intro i
    simp [old, subLetter]
  exact DFunLike.congr_fun h w

lemma slide_mul (l r a b : Old n) :
    (slide l r).comp (slide a b) = slide (a * l) (r * b) := by
  have h : (subLetter l r).comp (subLetter a b) = subLetter (a * l) (r * b) := by
    apply FreeGroup.ext_hom
    rintro (_ | i)
    · have ht (x y : Old n) : subLetter x y letter = old x * letter * old y := by
        simp [subLetter, letter]
      change subLetter l r (subLetter a b letter) = subLetter _ _ letter
      rw [ht, map_mul, map_mul, sub_old, sub_old, ht, ht, map_mul, map_mul]
      simp only [mul_assoc]
    · simp [subLetter]
  apply MonoidHom.ext
  intro x
  exact Prod.ext (DFunLike.congr_fun h x.1) rfl

lemma slide_one : slide (1 : Old n) 1 = MonoidHom.id _ := by
  have h : subLetter (1 : Old n) 1 = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (_ | i) <;> simp [subLetter, letter]
  apply MonoidHom.ext
  intro x
  exact Prod.ext (DFunLike.congr_fun h x.1) rfl

lemma slide_cancel (l r : Old n) (x : Gamma n) :
    slide l⁻¹ r⁻¹ (slide l r x) = x := by
  rw [← MonoidHom.comp_apply, slide_mul, mul_inv_cancel, inv_mul_cancel, slide_one]
  rfl

lemma change_bij (w : Old n) : Bijective (change w) := by
  refine ⟨(show LeftInverse (slide (1 : Old n)⁻¹ w⁻¹) (change w) from
    slide_cancel 1 w).injective, ?_⟩
  intro x
  exact ⟨slide (1 : Old n)⁻¹ w⁻¹ x, by simpa [change] using slide_cancel (1 : Old n)⁻¹ w⁻¹ x⟩

variable {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
  {p : U → X} {d : Gamma n →* (U ≃ₜ U)}

lemma slide_real_mul {l r a b : Old n} (h : realizes p d (slide l r))
    (k : realizes p d (slide a b)) :
    realizes p d (slide (a * l) (r * b)) := by
  obtain ⟨f,F,hf,hF⟩ := h
  obtain ⟨g,G,hg,hG⟩ := k
  refine ⟨g.trans f, G.trans F, fun u => ?_, fun x u => ?_⟩
  · simp [hf, hg]
  · rw [← slide_mul]
    simp only [Homeomorph.trans_apply, hG, hF, MonoidHom.comp_apply]

lemma slide_real_inv {l r : Old n} (h : realizes p d (slide l r)) :
    realizes p d (slide l⁻¹ r⁻¹) := by
  obtain ⟨f,F,hf,hF⟩ := h
  refine ⟨f.symm,F.symm,fun u => ?_, fun x u => ?_⟩
  · apply f.injective
    rw [← hf, F.apply_symm_apply, f.apply_symm_apply]
  · apply F.injective
    have e : slide l r (slide l⁻¹ r⁻¹ x) = x := by
      simpa using slide_cancel l⁻¹ r⁻¹ x
    rw [F.apply_symm_apply, hF, e, F.apply_symm_apply]

lemma slide_real_one : realizes p d (slide 1 1) := by
  rw [slide_one]
  exact ⟨Homeomorph.refl _, Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩

lemma twist_all {R : Set (Old n)} (hs : generatorSlides p d R) (a : Old n) :
    realizes p d (twist a) := by
  induction a using FreeGroup.induction_on with
  | C1 => simpa [twist] using (slide_real_one (p := p) (d := d))
  | of i => exact hs.1 i
  | inv_of i h => exact slide_real_inv h
  | mul a b ha hb =>
    simpa [twist, mul_inv_rev] using slide_real_mul ha hb

lemma realizes_null {R : Set (Old n)} (hs : generatorSlides p d R) {w : Old n}
    (hw : PresentedGroup.mk R w = 1) : realizes p d (change w) := by
  refine null_induction R (fun z => realizes p d (change z))
    slide_real_one ?_ ?_ ?_ hs.2 hw
  · intro a b ha hb
    simpa [change] using slide_real_mul ha hb
  · intro a ha
    simpa [change] using slide_real_inv ha
  · intro a b hb
    have ht := twist_all hs a
    simpa [change] using slide_real_mul (slide_real_mul ht hb) (slide_real_inv ht)

lemma letter_fixes (R : Set (Old n)) (x : Cells R) : ((letter, 1) : Gamma n) • x = x := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    change (↑(((letter, 1) : Gamma n) * g) : Cells R) = ↑g
    rw [QuotientGroup.eq, stab_iff]
    simp [proj_letter]

-- Transport triviality of the action on sphere classes across the lift.
lemma fixes_transport {R : Set (Old n)} (hc : sphereClasses d R)
    {φ : Gamma n →* Gamma n} (hr : realizes p d φ)
    (a : Gamma n) (ha : ∀ x : Cells R, a • x = x) :
    ∀ x : Cells R, φ a • x = x := by
  obtain ⟨code, onto, classify, act⟩ := hc
  obtain ⟨_, H, _, equiv⟩ := hr
  intro x
  obtain ⟨g, hg⟩ := onto (Finsupp.single x 1)
  let f := move H.symm g
  have h : (move (d a) f).Homotopic f := by
    apply (classify _ _).mpr
    ext y
    simpa only [ha] using act a f y
  have hm : move H f = g := by
    ext y
    exact H.apply_symm_apply _
  have he : move H (move (d a) f) = move (d (φ a)) g := by
    ext y
    change H (d a (f y)) = d (φ a) (g y)
    rw [equiv]
    exact congrArg (d (φ a)) (H.apply_symm_apply _)
  have hh : (move H (move (d a) f)).Homotopic (move H f) :=
    (ContinuousMap.Homotopic.refl (⟨H, H.continuous⟩ : C(U,U))).comp h
  rw [he, hm] at hh
  have heq := act (φ a) g x
  rw [(classify _ _).mp hh, hg, Finsupp.single_eq_same] at heq
  by_contra hn
  rw [Finsupp.single_eq_of_ne hn] at heq
  exact zero_ne_one heq

lemma null_of_realizes {R : Set (Old n)} (hc : sphereClasses d R)
    {w : Old n} (hr : realizes p d (change w)) : PresentedGroup.mk R w = 1 := by
  have h := fixes_transport hc hr (letter,1) (letter_fixes R) (↑(1 : Gamma n))
  let b := change w (letter,1)
  change (↑(b * 1) : Cells R) = ↑(1 : Gamma n) at h
  rw [mul_one] at h
  have hb : b ∈ stabilizer R := by
    simpa using QuotientGroup.eq.mp h.symm
  have he := in_equalizer R b hb
  change project R (subLetter 1 w letter) = PresentedGroup.mk R 1 at he
  have ht : subLetter 1 w letter = old 1 * letter * old w := by
    simp [subLetter, letter]
  simpa [ht, proj_letter, project_old] using he

end
end SlideProof

open SlideProof

theorem OMA.solution : type_of% @OMA.S_mo_278412.main := by
  refine ⟨ambient, fun R g => stab_iff R g, ?_⟩
  intro n m _ R _ X U _ _ _ _ _ _ _ _ p d _ hc hs
  have eqv (w : Old n) : realizes p d (change w) ↔ PresentedGroup.mk R w = 1 :=
    ⟨null_of_realizes hc, realizes_null hs⟩
  exact ⟨fun w => ⟨change_bij w, eqv w⟩, fun hbad h =>
    hbad (h.of_eq fun w => eqv (FreeGroup.mk w))⟩

