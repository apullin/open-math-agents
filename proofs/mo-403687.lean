import OMAStatements.S_mo_403687

-- Problem: Subgroups of $\operatorname{GL}(n,q)$ transitive on non-zero vectors
-- Upstream: formal-conjectures statements/mo-403687.lean:0 (declaration OMA.S_mo_403687.main)
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_403687.main := by
  intro K V _ _ _ _ x y hx hy
  classical
  have basisContaining (v : V) (hv : v ≠ 0) :
      ∃ s : Set V, ∃ b : Module.Basis s K V, v ∈ Set.range b := by
    have h : LinearIndepOn K id ({v} : Set V) :=
      (linearIndepOn_singleton_iff K).2 hv
    let i : h.extend (Set.subset_univ _) :=
      ⟨v, Module.Basis.subset_extend h (Set.mem_singleton v)⟩
    exact ⟨_, Module.Basis.extend h, i, Module.Basis.extend_apply_self h i⟩
  obtain ⟨sx, bx, i, hi⟩ := basisContaining x hx
  obtain ⟨sy, by', j, hj⟩ := basisContaining y hy
  let e := bx.indexEquiv by'
  refine ⟨bx.equiv by' (e.trans (Equiv.swap (e i) j)), ?_⟩
  rw [← hi, Module.Basis.equiv_apply, Equiv.trans_apply, Equiv.swap_apply_left, hj]
