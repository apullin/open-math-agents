import OMAStatements.S_mo_51834

-- Problem: mo-51834
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_51834

private theorem transferChoice {U : Type} {E : U → U → Prop} {L : ℕ → U → Prop}
    (up : ∀ n x, L n x → L (n + 1) x)
    (down : ∀ n x y, E x y → L n y → L n x)
    {n : ℕ} {F C : U} (hF : L n F) (hC : ChoiceSet E (L (n + 1)) C F)
    {P : U → Prop} (incl : ∀ z, L n z → P z) (mem : P C) :
    ChoiceSet E P C F := by
  refine ⟨mem, ?_, hC.2.2⟩
  intro X _ hXF
  have hX := down n X F hXF hF
  obtain ⟨z, ⟨_, hzX, hzC⟩, unique⟩ := hC.2.1 X (up n X hX) hXF
  refine ⟨z, ⟨incl z (down n z X hzX hX), hzX, hzC⟩, ?_⟩
  rintro w ⟨_, hwX, hwC⟩
  exact unique w ⟨up n w (down n w X hwX hX), hwX, hwC⟩

theorem OMA.solution : type_of% @OMA.S_mo_51834.main := by
  intro U E L up down step
  constructor
  · rintro F ⟨⟨n, hF⟩, hadm⟩
    obtain ⟨C, hC⟩ := step n F ⟨hF, hadm⟩
    exact ⟨C, transferChoice up down hF hC (fun _ hz => ⟨n, hz⟩) ⟨n + 1, hC.1⟩⟩
  · intro n cover subsets F hadm
    obtain ⟨C, hC⟩ := step n F hadm
    obtain ⟨u, hu, bound⟩ := cover F hadm.1
    refine ⟨C, transferChoice up down hadm.1 hC (fun _ hz => hz) ?_⟩
    apply subsets C u hC.1 hu
    intro z hz
    obtain ⟨X, hXF, hzX⟩ := hC.2.2 z hz
    exact bound X z hXF hzX
