import OMAStatements.S_mo_416070

-- Problem: mo-416070
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

private theorem etale_open_iff_mono {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    IsOpenImmersion f ↔ Mono f :=
  ⟨fun _ => inferInstance, fun _ => IsOpenImmersion.of_flat_of_mono f⟩

private theorem etale_site_mono_iff {Y : Scheme.{u}} {U V : Y.Etale} (φ : U ⟶ V) :
    Mono φ.left ↔ Mono φ := by
  -- The composite forgetful functor is faithful and preserves pullbacks.
  let F := Scheme.Etale.forget Y ⋙ Over.forget Y
  change Mono (F.map φ) ↔ Mono φ
  exact ⟨fun h => F.mono_of_mono_map h, fun _ => inferInstance⟩

theorem OMA.solution : type_of% @OMA.S_mo_416070.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f hf
    exact etale_open_iff_mono f
  · intro Y U V φ
    exact (etale_open_iff_mono φ.left).trans (etale_site_mono_iff φ)
  · intro X Y f hf
    exact (etale_open_iff_mono f).trans (pullback.isIso_diagonal_iff f).symm
