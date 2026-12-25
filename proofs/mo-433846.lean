import OMAStatements.S_mo_433846

-- Problem: mo-433846
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_433846.main := by
  intro G X H _ _ _ o r hr₀ hr F hF hn
  let f : MulAction.stabilizer G o →* H :=
    { toFun := fun h => F h.val o
      map_one' := by
        change F 1 o = 1
        simpa only [hr₀] using hn o
      map_mul' := by
        intro a b
        change F (a.val * b.val) o = F a.val o * F b.val o
        rw [hF, MulAction.mem_stabilizer_iff.mp b.property] }
  refine ⟨f, ?_, ?_⟩
  · intro g x h he
    have e : r (g • x) * h.val = g * r x := by
      rw [he, mul_assoc, mul_inv_cancel_left]
    have eq := congrArg (fun a => F a o) e
    change F (r (g • x) * h.val) o = F (g * r x) o at eq
    rw [hF, hF, MulAction.mem_stabilizer_iff.mp h.property, hr, hn, hn, one_mul, mul_one] at eq
    exact eq
  · intro k hk
    apply MonoidHom.ext
    intro h
    apply hk h.val o h
    rw [MulAction.mem_stabilizer_iff.mp h.property, hr₀, inv_one, one_mul, mul_one]
