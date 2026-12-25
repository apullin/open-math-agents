import OMAStatements.S_mo_241782

-- Problem: mo-241782
-- Credit: @apullin

theorem OMA.solution : type_of% @OMA.S_mo_241782.main := by
  refine ⟨fun t _ ht n => ?_, by norm_num [OMA.S_mo_241782.jonesP], fun d hd C => ?_⟩
  · induction n with
    | zero => norm_num [OMA.S_mo_241782.jonesP]
    | succ n ih =>
      simp only [OMA.S_mo_241782.jonesP]
      constructor <;> nlinarith
  · obtain ⟨n, -, hn⟩ := exists_nat_pow_near (le_max_left 1 C) hd
    exact ⟨n, (le_max_right 1 C).trans_lt hn⟩
