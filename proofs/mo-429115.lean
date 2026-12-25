import OMAStatements.S_mo_429115

-- Problem: mo-429115
-- Credit: @apullin
open CategoryTheory MonoidalCategory Limits Pretriangulated
open OMA.S_mo_429115

universe v u

namespace Spectrum429115

variable {K : Type u} [Category.{v} K] [Preadditive K] [HasZeroObject K] [HasShift K ℤ]
  [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] [MonoidalCategory K]

-- The union of a nonempty chain stays proper, and a single member contains
-- both endpoints needed for extension closure.
theorem maximalProper {I : K → Prop} (hI : IsThickIdeal K I) (h1 : ¬ I (𝟙_ K)) :
    ∃ P : K → Prop, I ≤ P ∧ Maximal (fun J => IsThickIdeal K J ∧ ¬ J (𝟙_ K)) P := by
  let S : Set (K → Prop) := {J | IsThickIdeal K J ∧ ¬ J (𝟙_ K)}
  refine zorn_le_nonempty₀ S ?_ I ⟨hI, h1⟩
  intro c hc hchain J hJ
  let U : K → Prop := fun X => ∃ L ∈ c, L X
  refine ⟨U, ⟨?_, ?_⟩, fun L hL X hX => ⟨L, hL, hX⟩⟩
  · constructor
    · exact fun X hX => ⟨J, hJ, (hc hJ).1.zero X hX⟩
    · rintro X n ⟨L, hL, hX⟩
      exact ⟨L, hL, (hc hL).1.shift X n hX⟩
    · rintro T hT ⟨L, hL, hX⟩ ⟨M, hM, hZ⟩
      obtain ⟨N, hN, hLN, hMN⟩ := hchain.directedOn L hL M hM
      exact ⟨N, hN, (hc hN).1.ext T hT (hLN _ hX) (hMN _ hZ)⟩
    · rintro X Y r ⟨L, hL, hY⟩
      exact ⟨L, hL, (hc hL).1.retract X Y r hY⟩
    · rintro X Y ⟨L, hL, hX⟩
      exact ⟨L, hL, (hc hL).1.tensor X Y hX⟩
  · rintro ⟨L, hL, hL1⟩
    exact (hc hL).2 hL1

theorem closedSupport (x : K) : IsClosed (supp x) := by
  apply isOpen_compl_iff.mp
  exact TopologicalSpace.isOpen_generateFrom_of_mem
    (g := {U | ∃ y : K, U = (supp y)ᶜ}) ⟨x, rfl⟩

variable [MonoidalPreadditive K]

theorem thickZero : IsThickIdeal K IsZero where
  zero _ h := h
  shift X n h := (shiftFunctor K n).map_isZero h
  ext T hT := T.isZero₂_of_isZero₁₃ hT
  retract := by
    rintro X Y ⟨r⟩ hY
    rw [IsZero.iff_id_eq_zero, ← r.retract, hY.eq_of_tgt r.i 0, zero_comp]
  tensor X Y h := (tensorLeft Y).map_isZero h

variable [SymmetricCategory K] [∀ x : K, (tensorLeft x).CommShift ℤ]
  [∀ x : K, (tensorLeft x).IsTriangulated]

-- Pull back along left tensoring. Braiding exchanges the two left factors.
theorem thickColon {J : K → Prop} (hJ : IsThickIdeal K J) (x : K) :
    IsThickIdeal K (fun X => J (x ⊗ X)) where
  zero X hX := hJ.zero _ ((tensorLeft x).map_isZero hX)
  shift X n hX := hJ.retract _ _
    ⟨Retract.ofIso (((tensorLeft x).commShiftIso n).app X)⟩ (hJ.shift _ n hX)
  ext T hT := hJ.ext _ ((tensorLeft x).map_distinguished T hT)
  retract := by
    rintro X Y ⟨r⟩ hY
    exact hJ.retract _ _ ⟨r.map (tensorLeft x)⟩ hY
  tensor X Y hX := hJ.retract _ _
    ⟨Retract.ofIso ((α_ x Y X).symm ≪≫ (tensorRight X).mapIso (β_ x Y) ≪≫ α_ Y x X)⟩
    (hJ.tensor _ Y hX)

-- If X is outside a maximal proper ideal P, the colon by X is still proper,
-- so it must equal P.
theorem primeOver {I : K → Prop} (hI : IsThickIdeal K I) (h1 : ¬ I (𝟙_ K)) :
    ∃ P : Spc K, I ≤ P.1 := by
  obtain ⟨P, hIP, ⟨hP, hp⟩, hmax⟩ := maximalProper hI h1
  refine ⟨⟨P, hP, hp, ?_⟩, hIP⟩
  intro X Y hXY
  by_cases hX : P X
  · exact Or.inl hX
  have hc : ¬ P (X ⊗ 𝟙_ K) := fun h =>
    hX (hP.retract _ _ ⟨Retract.ofIso (ρ_ X).symm⟩ h)
  exact Or.inr (hmax ⟨thickColon hP X, hc⟩ (fun Z hZ => hP.tensor Z X hZ) Y hXY)

-- The annihilator of a contains b and misses the unit.
theorem primeContaining {a b : K} (hab : IsZero (a ⊗ b)) (ha : ¬ IsZero a) :
    ∃ P : Spc K, P.1 b := by
  obtain ⟨P, hP⟩ := primeOver (thickColon thickZero a)
    (fun h => ha (h.of_iso (ρ_ a).symm))
  exact ⟨P, hP b hab⟩

theorem generic_mem {U : Set Chrom} (h : IsOpen U) :
    U.Nonempty → (none : Chrom) ∈ U := by
  change TopologicalSpace.GenerateOpen {V | ∃ p n, V = (tower p n)ᶜ} U at h
  induction h with
  | basic s hs =>
    obtain ⟨p, n, rfl⟩ := hs
    rintro _ ⟨m, _, hm⟩
    cases hm
  | univ => exact fun _ => Set.mem_univ _
  | inter s t _ _ ih₁ ih₂ =>
    rintro ⟨x, hx, hy⟩
    exact ⟨ih₁ ⟨x, hx⟩, ih₂ ⟨x, hy⟩⟩
  | sUnion S _ ih =>
    rintro ⟨x, hx⟩
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
    exact Set.mem_sUnion.mpr ⟨s, hs, ih s hs ⟨x, hxs⟩⟩

theorem chromIrreducible : IrreducibleSpace Chrom where
  toNonempty := ⟨none⟩
  isPreirreducible_univ := by
    rintro U V hU hV ⟨x, _, hx⟩ ⟨y, _, hy⟩
    exact ⟨none, Set.mem_univ _, generic_mem hU ⟨x, hx⟩, generic_mem hV ⟨y, hy⟩⟩

end Spectrum429115

open Spectrum429115

theorem OMA.solution : type_of% @OMA.S_mo_429115.main := by
  refine ⟨?_, chromIrreducible⟩
  intro K _ _ _ _ _ _ _ _ _ _ _ a b f g h hT hab ha hb
  have excludes (P : Spc K) (hPa : P.1 a) (hPb : P.1 b) : False :=
    P.2.proper (P.2.ext (Triangle.mk f g h) hT hPa hPb)
  obtain ⟨P, hPb⟩ := primeContaining hab ha
  obtain ⟨Q, hQa⟩ := primeContaining (hab.of_iso (β_ b a)) hb
  have hPa : P ∈ supp a := fun hPa => excludes P hPa hPb
  have hQb : Q ∈ supp b := excludes Q hQa
  have hd : Disjoint (supp a) (supp b) := by
    apply Set.disjoint_left.mpr
    intro R hRa hRb
    exact (R.2.prime a b (R.2.zero _ hab)).elim hRa hRb
  have hu : supp a ∪ supp b = Set.univ := by
    apply Set.eq_univ_of_forall
    intro R
    by_cases hRa : R.1 a
    · exact Or.inr (excludes R hRa)
    · exact Or.inl hRa
  have hn : ¬ PreconnectedSpace (Spc K) := by
    intro hc
    obtain ⟨R, _, hRa, hRb⟩ := isPreconnected_closed_iff.mp hc.isPreconnected_univ
      _ _ (closedSupport a) (closedSupport b) hu.ge
      ⟨P, Set.mem_univ _, hPa⟩ ⟨Q, Set.mem_univ _, hQb⟩
    exact Set.disjoint_left.mp hd hRa hRb
  refine ⟨⟨closedSupport a, closedSupport b, ⟨P, hPa⟩, ⟨Q, hQb⟩, hd, hu⟩, hn, ⟨?_⟩⟩
  intro e
  letI : IrreducibleSpace Chrom := chromIrreducible
  exact hn (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)

