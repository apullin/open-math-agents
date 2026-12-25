import OMAStatements.S_mo_324444

-- Problem: mo-324444
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_324444

namespace IgusaUnits

variable {p : ℕ} [Fact (Nat.Prime p)]

-- Adjacent reductions give the divisibility needed for the Cauchy sequence.
theorem lift_values (t : UnitTower p) :
    ∃ x : ℤ_[p], ∀ n, PadicInt.toZModPow n x = (t.val n).val := by
  let f : ℕ → ℤ := fun n => (t.val n).val.val
  have hf (n : ℕ) : (f n : ZMod (p ^ n)) = (t.val n).val := by
    simp only [f, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hd (n : ℕ) : (p : ℤ) ^ n ∣ f (n + 1) - f n := by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub, hf]
    have h := t.compat n
    rw [← hf (n + 1), map_intCast] at h
    exact h.symm
  exact ⟨PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f p hd),
    fun n => (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p hd n).trans (hf n)⟩

def inverseTower (t : UnitTower p) : UnitTower p where
  val n := (t.val n)⁻¹
  compat n := by
    let r := ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
    have h : Units.map r.toMonoidHom (t.val (n + 1)) = t.val n :=
      Units.ext (t.compat n)
    change (Units.map r.toMonoidHom ((t.val (n + 1))⁻¹)).val = ((t.val n)⁻¹).val
    rw [map_inv, h]

theorem tower_ext {s t : UnitTower p} (h : ∀ n, s.val n = t.val n) : s = t := by
  cases s
  cases t
  rw [UnitTower.mk.injEq]
  exact funext h

theorem tower_injective : Function.Injective (toTower p) := by
  intro u v h
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  exact congrArg (fun t : UnitTower p => (t.val n).val) h

theorem tower_surjective : Function.Surjective (toTower p) := by
  intro t
  obtain ⟨x, hx⟩ := lift_values t
  obtain ⟨y, hy⟩ := lift_values (inverseTower t)
  have hxy : x * y = 1 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [map_mul, hx, hy, map_one]
    exact (t.val n).val_inv
  exact ⟨Units.mkOfMulEqOne x y hxy, tower_ext fun n => Units.ext (hx n)⟩

theorem tower_mul (u v : ℤ_[p]ˣ) :
    toTower p (u * v) = mulTower p (toTower p u) (toTower p v) := by
  apply tower_ext
  intro n
  exact map_mul (Units.map (PadicInt.toZModPow n).toMonoidHom) u v

end IgusaUnits

open IgusaUnits

theorem OMA.solution : type_of% @OMA.S_mo_324444.main := by
  intro p hp
  refine ⟨⟨tower_injective, tower_surjective⟩, tower_mul, ?_⟩
  intro s t
  obtain ⟨u, rfl⟩ := tower_surjective s
  obtain ⟨v, rfl⟩ := tower_surjective t
  refine ⟨v / u, ?_, ?_⟩
  · simp only [← tower_mul, div_mul_cancel]
  · intro g hg
    rw [← tower_mul] at hg
    exact eq_div_iff_mul_eq'.mpr (tower_injective hg)
