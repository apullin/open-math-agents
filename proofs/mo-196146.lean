import OMAStatements.S_mo_196146

-- Problem: mo-196146
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_196146

namespace BVEdge

variable {B : Bicomplex} {n : ℕ}

theorem D_apply (x : Tot B n) (p q : ℕ) (h : p + q = n + 1) :
    totD B n x p q h = d0Part B n x p q h + d1Part B n x p q h := rfl

theorem edge_here (a : B.C n 0) (h : n + 0 = n) :
    edgeIncl B n a n 0 h = a := by
  simp [edgeIncl, DFunLike.coe]

theorem edge_high (a : B.C n 0) (p q : ℕ) (h : p + (q + 1) = n) :
    edgeIncl B n a p (q + 1) h = 0 := by
  simp [edgeIncl, DFunLike.coe]

theorem square (B : Bicomplex) (n : ℕ) (x : Tot B n) :
    totD B (n + 1) (totD B n x) = 0 := by
  funext p q h
  change totD B (n + 1) (totD B n x) p q h = 0
  rcases p with _ | _ | p <;> rcases q with _ | _ | q <;>
    simp [D_apply, d0Part, d1Part, map_add, B.d0_sq, B.d1_sq, B.anticomm]

theorem edge_D (B : Bicomplex) (n : ℕ) (a : B.C n 0) (ha : B.d0 n 0 a = 0) :
    totD B n (edgeIncl B n a) = edgeIncl B (n + 1) (B.d1 n 0 a) := by
  funext p q h
  rcases q with _ | _ | q
  · obtain rfl : p = n + 1 := by omega
    simp [D_apply, d0Part, d1Part, edge_here]
  · have hp : p = n := by omega
    subst p
    rw [D_apply, edge_high]
    have hz : d1Part B n (edgeIncl B n a) n 1 h = 0 := by
      cases n <;> simp [d1Part, edge_high]
    simp [d0Part, edge_here, ha, hz]
  · cases p <;> simp [D_apply, d0Part, d1Part, edge_high]

-- All columns strictly to the left of k vanish.
def Clear (x : Tot B n) (k : ℕ) : Prop :=
  ∀ p q (h : p + q = n), p < k → x p q h = 0

theorem leading {x : Tot B n} {k : ℕ} (hx : Clear x k)
    (q : ℕ) (h : k + q = n) :
    totD B n x k (q + 1) (by omega) = B.d0 k q (x k q h) := by
  cases k with
  | zero => simp [D_apply, d0Part, d1Part]
  | succ p => simp [D_apply, d0Part, d1Part, hx p (q + 1) (by omega) (by omega)]

theorem clear_D {x : Tot B n} {k : ℕ} (hx : Clear x k) :
    Clear (totD B n x) k := by
  intro p q h hp
  rw [D_apply]
  have hv : d0Part B n x p q h = 0 := by
    cases q with
    | zero => rfl
    | succ q => simp [d0Part, hx p q (by omega) hp]
  rw [hv, zero_add]
  cases p with
  | zero => rfl
  | succ p => simp [d1Part, hx p q (by omega) (by omega)]

theorem slot {k q : ℕ} (h : k + q = n) (a : B.C k q) :
    ∃ z : Tot B n, Clear z k ∧ z k q h = a := by
  let z : Tot B n := fun p r _ =>
    if e : p = k ∧ r = q then e.1 ▸ e.2 ▸ a else 0
  refine ⟨z, ?_, ?_⟩
  · intro p r _ hp
    simp [z, hp.ne]
  · simp [z]

-- The right hand side of D x may have a nonzero edge component.
theorem eliminate (hB : VerticalAcyclic B) (x : Tot B (n + 1))
    (hx : Clear (totD B (n + 1) x) (n + 2)) (k : ℕ) (hk : k ≤ n + 1) :
    ∃ y : Tot B n, Clear (x - totD B n y) k := by
  induction k with
  | zero => exact ⟨0, fun _ _ _ hp => by omega⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih (by omega)
    let w := x - totD B n y
    have hw : Clear w k := hy
    have hd : totD B (n + 1) w = totD B (n + 1) x := by
      unfold w
      rw [map_sub, square, sub_zero]
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
    have hc : B.d0 k (q + 1) (w k (q + 1) (by omega)) = 0 := by
      rw [← leading hw, hd]
      exact hx _ _ _ (by omega)
    obtain ⟨a, ha⟩ := hB k q _ hc
    obtain ⟨z, hz, hza⟩ := slot hq.symm a
    refine ⟨y + z, ?_⟩
    rw [map_add, ← sub_sub]
    intro p r h hp
    change w p r h - totD B n z p r h = 0
    apply sub_eq_zero.mpr
    by_cases he : p < k
    · rw [hw p r h he, clear_D hz p r h he]
    · have ep : p = k := by omega
      have er : r = q + 1 := by omega
      subst p r
      rw [leading hz q hq.symm, hza, ha]

theorem clear_zero : Clear (0 : Tot B n) n := by
  intro p q h _
  rfl

theorem clear_edge (a : B.C n 0) : Clear (edgeIncl B n a) n := by
  intro p q h hp
  cases q with
  | zero => omega
  | succ q => exact edge_high a p q h

theorem extract_edge (x : Tot B n) (hx : Clear x n)
    (hd : Clear (totD B n x) (n + 1)) :
    ∃ a : B.C n 0, B.d0 n 0 a = 0 ∧ x = edgeIncl B n a := by
  refine ⟨x n 0 rfl, ?_, ?_⟩
  · rw [← leading hx]
    exact hd _ _ _ (by omega)
  · funext p q h
    cases q with
    | zero =>
      have hp : p = n := by omega
      subst p
      exact (edge_here _ _).symm
    | succ q => rw [hx p _ h (by omega), edge_high]

theorem normalize (hB : VerticalAcyclic B) (x : Tot B (n + 1))
    (hd : Clear (totD B (n + 1) x) (n + 2)) :
    ∃ (a : B.C (n + 1) 0) (y : Tot B n),
      B.d0 (n + 1) 0 a = 0 ∧ x = edgeIncl B (n + 1) a + totD B n y := by
  obtain ⟨y, hy⟩ := eliminate hB x hd (n + 1) le_rfl
  have h : Clear (totD B (n + 1) (x - totD B n y)) (n + 2) := by
    rw [map_sub, square, sub_zero]
    exact hd
  obtain ⟨a, ha, he⟩ := extract_edge _ hy h
  exact ⟨a, y, ha, sub_eq_iff_eq_add.mp he⟩

theorem edge_inj : Function.Injective (edgeIncl B n) := by
  intro a b h
  have he := congrArg (fun t : Tot B n => t n 0 rfl) h
  simpa only [edge_here] using he

end BVEdge

open BVEdge

theorem OMA.solution : type_of% @OMA.S_mo_196146.main := by
  refine ⟨square, ?_, edge_D, ?_⟩
  · intro B n a h0 h1
    rw [edge_D B n a h0, h1, map_zero]
  intro B hB
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, he⟩ := extract_edge x (fun _ _ _ hp => by omega)
      (by rw [hx]; exact clear_zero)
    refine ⟨a, ha, edge_inj (B := B) (n := 1) ?_, he⟩
    rw [← edge_D B 0 a ha, ← he, hx, map_zero]
  · intro m x hx
    obtain ⟨a, y, ha, he⟩ := BVEdge.normalize hB x (by rw [hx]; exact clear_zero)
    refine ⟨a, y, ha, edge_inj (B := B) (n := m + 2) ?_, he⟩
    rw [he, map_add, square, add_zero, edge_D B _ a ha] at hx
    rw [hx, map_zero]
  · rintro m a _ _ ⟨y, hy⟩
    have hd : Clear (totD B m y) (m + 1) := by rw [hy]; exact clear_edge a
    cases m with
    | zero =>
      obtain ⟨b, hb, he⟩ := extract_edge y (fun _ _ _ hp => by omega) hd
      rw [he, edge_D B _ b hb] at hy
      exact ⟨b, hb, edge_inj hy⟩
    | succ m =>
      obtain ⟨b, z, hb, he⟩ := BVEdge.normalize hB y hd
      rw [he, map_add, square, add_zero, edge_D B _ b hb] at hy
      exact ⟨b, hb, edge_inj hy⟩
