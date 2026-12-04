import OMAStatements.S_mo_317221

-- Problem: mo-317221
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  cases n with
  | zero =>
    omega
  | succ m =>
    have hm : s m ≤ L := hprev m (Nat.lt_succ_self m)
    have hs : s (m + 1) ≤ s m + 1 := hstep m
    omega
