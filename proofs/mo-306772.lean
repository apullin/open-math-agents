import OMAStatements.S_mo_306772

-- Problem: mo-306772
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_306772

namespace STTSoundness

variable {D : Type} {Γ Δ : Tys}

def pull (r : Ren Γ Δ) (ρ : Env D Δ) : Env D Γ :=
  fun t x => ρ t (r t x)

lemma pull_lift (r : Ren Γ Δ) (ρ : Env D Δ) {s : Ty} (d : Dom D s) :
    pull (r.lift s) (ρ.push d) = (pull r ρ).push d := by
  funext t x
  cases x <;> rfl

lemma pull_point {s : Ty} (y : Var Γ s) (ρ : Env D Γ) :
    pull (point y) ρ = ρ.push (ρ s y) := by
  funext t x
  cases x <;> rfl

lemma val_ren (r : Ren Γ Δ) (ρ : Env D Δ) {ts : Tys} (a : Args Γ ts) :
    (a.ren r).val ρ = a.val (pull r ρ) := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (Prod.mk (ρ _ (r _ x))) ih

lemma holds_ren (r : Ren Γ Δ) (ρ : Env D Δ) (φ : Fml Γ) :
    (φ.ren r).Holds ρ ↔ φ.Holds (pull r ρ) := by
  induction φ generalizing Δ with
  | app R a => simp only [Fml.ren, Fml.Holds, val_ren]; rfl
  | bot => rfl
  | imp _ _ ih ik => simp only [Fml.ren, Fml.Holds, ih, ik]
  | all t φ ih => simp only [Fml.ren, Fml.Holds, ih, pull_lift]

lemma holds_up (ρ : Env D Γ) {s : Ty} (d : Dom D s) (φ : Fml Γ) :
    (φ.ren (up Γ s)).Holds (ρ.push d) ↔ φ.Holds ρ :=
  holds_ren _ _ _

lemma list_induction {P : Tys → Prop} (nil : P .nil)
    (cons : ∀ t ts, P ts → P (.cons t ts)) (ts : Tys) : P ts :=
  Tys.rec (motive_1 := fun _ => True) (motive_2 := P)
    trivial (fun _ _ => trivial) nil (fun t ss _ => cons t ss) ts

-- Push the tail first, in the same order as the quantifiers in alls.
def plug (ρ : Env D Γ) : (ts : Tys) → Doms D ts → Env D (extend ts Γ)
  | .nil, _ => ρ
  | .cons t ts, ds => (plug ρ ts ds.2).push ds.1

lemma plug_up (ρ : Env D Γ) (ts : Tys) (ds : Doms D ts) (s : Ty) (x : Var Γ s) :
    plug ρ ts ds s (upN ts s x) = ρ s x := by
  induction ts using list_induction with
  | nil => rfl
  | cons t ts ih => exact ih ds.2

lemma plug_lift (r : Ren Γ Δ) (ρ : Env D Δ) (ts : Tys) (ds : Doms D ts) :
    pull (liftN r ts) (plug ρ ts ds) = plug (pull r ρ) ts ds := by
  induction ts using list_induction with
  | nil => rfl
  | cons t ts ih =>
    exact (pull_lift (liftN r ts) (plug ρ ts ds.2) (s := t) ds.1).trans
      (congrArg (fun η : Env D (extend ts Γ) => η.push (s := t) ds.1) (ih ds.2))

lemma val_vars (ρ : Env D Γ) (ts : Tys) (ds : Doms D ts) :
    (vars ts).val (plug ρ ts ds) = ds := by
  induction ts using list_induction with
  | nil => exact Subsingleton.elim (α := Unit) _ _
  | cons t ts ih =>
    erw [vars, Args.val, val_ren]
    exact congrArg (Prod.mk ds.1) (ih ds.2)

lemma holds_alls (ρ : Env D Γ) (ts : Tys) (φ : Fml (extend ts Γ))
    (h : ∀ ds, φ.Holds (plug ρ ts ds)) : (alls ts φ).Holds ρ := by
  induction ts using list_induction with
  | nil => exact h ()
  | cons t ts ih =>
    apply ih (.all t φ)
    intro ds d
    exact h (d, ds)

lemma holds_and (ρ : Env D Γ) (φ ψ : Fml Γ) :
    (φ.and ψ).Holds ρ ↔ φ.Holds ρ ∧ ψ.Holds ρ := by
  change (¬ (φ.Holds ρ → ¬ ψ.Holds ρ)) ↔ _
  simp

lemma holds_iff (ρ : Env D Γ) (φ ψ : Fml Γ) :
    (φ.iff ψ).Holds ρ ↔ (φ.Holds ρ ↔ ψ.Holds ρ) := by
  rw [Fml.iff, holds_and]
  exact iff_iff_implies_and_implies.symm

lemma holds_ex (ρ : Env D Γ) (t : Ty) (φ : Fml (.cons t Γ)) :
    (Fml.ex t φ).Holds ρ ↔ ∃ d : Dom D t, φ.Holds (ρ.push d) := by
  change (¬ ∀ d : Dom D t, ¬ φ.Holds (ρ.push d)) ↔ _
  simp

lemma holds_comp (ρ : Env D Γ) (ts : Tys) (φ : Fml (extend ts Γ)) :
    (comprehension ts φ).Holds ρ := by
  let R : Dom D (.rel ts) := fun ds => φ.Holds (plug ρ ts ds)
  rw [comprehension, holds_ex]
  refine ⟨R, holds_alls _ _ _ ?_⟩
  intro ds
  rw [holds_iff, holds_ren, plug_lift, Fml.Holds, plug_up, val_vars]
  rfl

lemma push_hyps {H : Set (Fml Γ)} (ρ : Env D Γ) {s : Ty} (d : Dom D s)
    (h : ∀ ψ ∈ H, ψ.Holds ρ) :
    ∀ ψ ∈ Fml.ren (up Γ s) '' H, ψ.Holds (ρ.push d) := by
  rintro _ ⟨ψ, hψ, rfl⟩
  exact (holds_up ρ d ψ).2 (h ψ hψ)

theorem sound (T : Set (Fml Γ)) (φ : Fml Γ) (p : Prf T φ)
    (D : Type) [Nonempty D] (ρ : Env D Γ) (h : ∀ ψ ∈ T, ψ.Holds ρ) : φ.Holds ρ := by
  induction p with
  | hyp hp => exact h _ hp
  | impI _ ih =>
    intro hp
    apply ih ρ
    intro ψ hψ
    rcases Set.mem_insert_iff.mp hψ with rfl | hm
    · exact hp
    · exact h ψ hm
  | impE _ _ ih ik => exact ih ρ h (ik ρ h)
  | dne _ ih => exact Classical.byContradiction (ih ρ h)
  | allI _ ih =>
    intro d
    exact ih _ (push_hyps ρ d h)
  | allE y _ ih =>
    rw [holds_ren, pull_point]
    exact ih ρ h (ρ _ y)
  | nonempty _ ih =>
    obtain ⟨d⟩ := ‹Nonempty D›
    exact (holds_up ρ (s := .i) d _).mp (ih _ (push_hyps ρ (s := .i) d h))
  | comp ts ψ => exact holds_comp ρ ts ψ

def emptyEnv (D : Type) : Env D .nil := fun _ x => nomatch x

lemma consistent : ¬ Prf (∅ : Set (Fml .nil)) .bot := by
  intro p
  exact sound _ _ p Unit (emptyEnv Unit) (by simp)

lemma finite_dom (t : Ty) : Finite (Dom Unit t) := by
  induction t using Ty.rec (motive_2 := fun ts => Finite (Doms Unit ts)) with
  | i => exact inferInstanceAs (Finite Unit)
  | rel ts ih => exact inferInstanceAs (Finite (Doms Unit ts → Prop))
  | nil => exact inferInstanceAs (Finite Unit)
  | cons s ts ih ik => exact inferInstanceAs (Finite (Dom Unit s × Doms Unit ts))

lemma no_max_infinite [Nonempty D] (R : D → D → Prop)
    (irr : ∀ x, ¬ R x x) (tr : ∀ x y z, R x y → R y z → R x z)
    (step : ∀ x, ∃ y, R x y) : Infinite D := by
  apply not_finite_iff_infinite.mp
  intro h
  let predSet (x : D) := {z | R z x}
  obtain ⟨x, _, hx⟩ := Set.finite_univ.exists_maximalFor predSet Set.univ Set.univ_nonempty
  obtain ⟨y, hxy⟩ := step x
  have hsub : predSet x ⊆ predSet y := fun z hz => tr z x y hz hxy
  have hback : predSet y ⊆ predSet x := hx (Set.mem_univ y) hsub
  exact irr x (hback hxy)

-- A strict transitive relation with a successor at every point.
def edge (r : Var Γ (.rel (.cons .i (.cons .i .nil)))) (x y : Var Γ .i) : Fml Γ :=
  .app r (.cons x (.cons y .nil))

def irreflexiveAx : Fml binary :=
  .all .i (edge (.succ .zero) .zero .zero).neg

def transBody (r : Var Γ (.rel (.cons .i (.cons .i .nil)))) (x y z : Var Γ .i) : Fml Γ :=
  .imp (edge r x y) (.imp (edge r y z) (edge r x z))

def transitiveAx : Fml binary :=
  .all .i (.all .i (.all .i (
    transBody (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero)))

def successorAx : Fml binary :=
  .all .i (.ex .i (edge (.succ (.succ .zero)) (.succ .zero) .zero))

def infinityAx : Fml binary :=
  irreflexiveAx.and (transitiveAx.and successorAx)

lemma first_order : infinityAx.FirstOrder := by
  simp [infinityAx, irreflexiveAx, transitiveAx, successorAx, transBody, edge, Fml.FirstOrder,
    Fml.and, Fml.neg, Fml.ex]

def relation (ρ : Env D binary) (x y : D) : Prop :=
  (show Doms D (.cons .i (.cons .i .nil)) → Prop from ρ _ .zero) (x, y, ())

lemma holds_infinity (ρ : Env D binary) :
    infinityAx.Holds ρ ↔
      (∀ x, ¬ relation ρ x x) ∧
      (∀ x y z, relation ρ x y → relation ρ y z → relation ρ x z) ∧
      (∀ x, ∃ y, relation ρ x y) := by
  simp only [infinityAx, holds_and, irreflexiveAx, transitiveAx, successorAx,
    Fml.Holds, holds_ex]
  rfl

def natEnv : Env ℕ binary :=
  (emptyEnv ℕ).push (s := .rel (.cons .i (.cons .i .nil)))
    (fun ds : ℕ × ℕ × Unit => ds.1 < ds.2.1)

lemma nat_model : infinityAx.Holds natEnv := by
  apply (holds_infinity natEnv).2
  exact ⟨Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun x => ⟨x + 1, Nat.lt_succ_self x⟩⟩

lemma infinity_consistent : ¬ Prf {infinityAx} .bot := by
  intro p
  apply sound _ _ p ℕ natEnv
  rintro ψ h
  rw [Set.mem_singleton_iff.mp h]
  exact nat_model

end STTSoundness

open STTSoundness

theorem OMA.solution : type_of% @OMA.S_mo_306772.main := by
  refine ⟨fun T φ => sound T φ, ⟨consistent, finite_dom⟩,
    infinityAx, first_order, ?_, infinity_consistent⟩
  intro D hD ρ h
  obtain ⟨irr, tr, step⟩ := (holds_infinity ρ).mp h
  exact no_max_infinite (relation ρ) irr tr step
