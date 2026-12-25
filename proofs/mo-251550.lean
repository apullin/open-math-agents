import OMAStatements.S_mo_251550

-- Problem: mo-251550
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_251550

namespace OrdinalTheory

def test (P : ℕ → Bool) (x : ℕ) : Bool :=
  match x with
  | 0 => true
  | n + 1 => prefixAll P n

theorem test_step (P : ℕ → Bool) (n : ℕ) : test P (n + 1) = (test P n && P n) := by
  cases n <;> simp [test, prefixAll]

theorem test_primrec {P : ℕ → Bool} (hp : Primrec P) : Primrec (test P) := by
  have step : Primrec₂ (fun (n : ℕ) (b : Bool) => b && P n) :=
    Primrec.and.comp Primrec.snd (hp.comp Primrec.fst)
  apply (Primrec.nat_rec₁ true step).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [test_step, ← ih]

-- The next failed prefix is strictly below the current one.
theorem test_sound {P : ℕ → Bool}
    (h : holdsN (.ti (twistedOmegaSucc P) (test P))) : ∀ n, P n = true := by
  have hall : ∀ x, test P x = true := by
    apply h
    intro x ih
    cases x with
    | zero => rfl
    | succ n =>
      change prefixAll P n = true
      by_contra bad
      have bad' : prefixAll P (n + 1) ≠ true := by simp [prefixAll, bad]
      exact bad' (ih (n + 2) (by simp [twistedOmegaSucc, bad, bad']))
  intro n
  have hn := hall (n + 1)
  rwa [test_step, hall n, Bool.true_and] at hn

theorem sound (T : Set OrdSent) (φ : OrdSent) (ht : ∀ ψ ∈ T, holdsN ψ)
    (d : Derives T φ) : holdsN φ := by
  induction d with
  | ax h => exact ht _ h
  | exfalso _ ih => exact False.elim ih
  | twisted_pi01 _ _ ih => exact test_sound ih
  | @ti_pullback r₁ r₂ P f g inRange _ _ _ mem left ord _ _ ih =>
    intro step x
    have onImage (z : ℕ) : inRange (f z) = true := (mem _).2 ⟨z, rfl⟩
    have hall : ∀ y, (if inRange y then P (g y) else true) = true := by
      apply ih
      intro y hy
      dsimp only
      split
      next h =>
        obtain ⟨z, rfl⟩ := (mem y).1 h
        rw [left]
        apply step
        intro w hw
        simpa only [onImage, if_true, left] using hy (f w) ((ord w z).1 hw)
      next => rfl
    simpa only [onImage, if_true, left] using hall (f x)

theorem consistent (Base : Set OrdSent) (r : ℕ → ℕ → Prop)
    (hb : ∀ ψ ∈ Base, holdsN ψ) (hw : WellFounded r) :
    ¬ Derives (F Base r) .falsum := by
  intro d
  apply sound _ _ _ d
  rintro ψ (h | ⟨P, _, rfl⟩)
  · exact hb ψ h
  · intro step x
    exact hw.induction x step

theorem strength (Base : Set OrdSent) (r : ℕ → ℕ → Prop) (P : ℕ → Bool)
    (hp : Primrec P) : Derives (F Base r) (.ti r P) :=
  .ax (Or.inr ⟨P, hp, rfl⟩)

theorem transfer {T U : Set OrdSent} (h : ∀ ψ ∈ T, Derives U ψ)
    (φ : OrdSent) (d : Derives T φ) : Derives U φ := by
  induction d with
  | ax ha => exact h _ ha
  | exfalso _ ih => exact .exfalso ih
  | ti_pullback f g i hp hg hi mem left ord init _ ih =>
    exact .ti_pullback f g i hp hg hi mem left ord init ih
  | twisted_pi01 hp _ ih => exact .twisted_pi01 hp ih

theorem extension (Base : Set OrdSent) (r₁ r₂ : ℕ → ℕ → Prop)
    (f g : ℕ → ℕ) (i : ℕ → Bool) (hg : Primrec g) (hi : Primrec i)
    (mem : ∀ y, i y = true ↔ ∃ x, f x = y) (left : ∀ x, g (f x) = x)
    (ord : ∀ x y, r₁ x y ↔ r₂ (f x) (f y))
    (init : ∀ x y, r₂ y (f x) → ∃ z, f z = y) :
    ∀ φ, Derives (F Base r₁) φ → Derives (F Base r₂) φ := by
  apply transfer
  rintro ψ (h | ⟨P, hp, rfl⟩)
  · exact .ax (Or.inl h)
  · apply Derives.ti_pullback f g i hp hg hi mem left ord init
    apply strength
    exact (hi.cond (hp.comp hg) (.const true)).of_eq fun y => by cases i y <;> rfl

theorem omega_extension (Base : Set OrdSent) :
    ∀ φ, Derives (F Base ordOmega) φ → Derives (F Base ordOmegaSucc) φ := by
  apply extension Base ordOmega ordOmegaSucc Nat.succ Nat.pred
    (fun y => !(y == 0)) Primrec.pred
  · exact Primrec.not.comp (Primrec.beq.comp .id (.const 0))
  · rintro (_ | n) <;> simp
  · intro x; rfl
  · intro x y; rfl
  · rintro x (_ | n) h
    · contradiction
    · exact ⟨n, rfl⟩

theorem twist_irrefl (P : ℕ → Bool) (a : ℕ) : ¬ twistedOmegaSucc P a a := by
  cases a <;> simp [twistedOmegaSucc]

theorem twist_trans (P : ℕ → Bool) (a b c : ℕ) :
    twistedOmegaSucc P a b → twistedOmegaSucc P b c → twistedOmegaSucc P a c := by
  cases a <;> cases b <;> cases c <;> simp [twistedOmegaSucc] <;> grind

theorem twist_total (P : ℕ → Bool) (a b : ℕ) :
    a ≠ b → twistedOmegaSucc P a b ∨ twistedOmegaSucc P b a := by
  cases a <;> cases b <;> simp [twistedOmegaSucc] <;> grind

theorem omega_wf : WellFounded ordOmegaSucc := by
  have hs (n : ℕ) : Acc ordOmegaSucc (n + 1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      constructor
      rintro (_ | m) h
      · contradiction
      · exact ih m h
  constructor
  rintro (_ | n)
  · constructor
    rintro (_ | m) h
    · contradiction
    · exact hs m
  · exact hs n

theorem twist_true {P : ℕ → Bool} (hp : ∀ n, P n = true) :
    WellFounded (twistedOmegaSucc P) ∧ ∀ a b, twistedOmegaSucc P a b ↔ ordOmegaSucc a b := by
  have good (n : ℕ) : prefixAll P n = true := by
    induction n with
    | zero => exact hp 0
    | succ n ih => simp [prefixAll, ih, hp]
  have heq : twistedOmegaSucc P = ordOmegaSucc := by
    funext a b
    cases a <;> cases b <;> simp [twistedOmegaSucc, ordOmegaSucc, good]
  rw [heq]
  exact ⟨omega_wf, fun _ _ => Iff.rfl⟩

end OrdinalTheory

open OrdinalTheory

theorem OMA.solution : type_of% @OMA.S_mo_251550.main := by
  refine ⟨sound, consistent, strength, extension, omega_extension, ?_⟩
  intro Base P hp
  refine ⟨twist_irrefl P, twist_trans P, twist_total P, ?_, twist_true⟩
  exact .twisted_pi01 hp (strength Base (twistedOmegaSucc P) (test P) (test_primrec hp))
