import OMAStatements.S_mo_509245

-- Problem: mo-509245
-- Credit: @apullin

open OMA.S_mo_509245

namespace TangleProof

def circles (s : Matching × ℕ) := closeCircles s.1 s.2

lemma white (w : List Step) (m : Matching) (n : ℕ) (hm : m ≠ .diag) :
    circles (w.foldl whiteStep (m, n)) = w.count .R + closeCircles m n := by
  induction w generalizing m n with
  | nil => simp [circles]
  | cons x w ih =>
    cases x <;> cases m <;>
      simp_all [List.count_cons, whiteStep, closeCircles] <;> omega

lemma black (w : List Step) (n : ℕ) :
    circles (w.foldl blackStep (.horiz, n)) = w.count .L + (n + 1) := by
  induction w generalizing n with
  | nil => simp [circles, closeCircles]
  | cons x w ih =>
    cases x <;> simp [List.count_cons, blackStep, ih] <;> omega

lemma selfSign (s : TangleState) (σ : Bool → ℤ) (hσ : ∀ b, σ b = 1 ∨ σ b = -1)
    (c : Crossing) (hc : isSelfCrossing s c) :
    crossingSign s σ c = crossingSign s (fun _ => 1) c := by
  cases h : isTwoComp s
  · simp [crossingSign, h]
  · have he : c.arc1 = c.arc2 := by simpa [isSelfCrossing, h] using hc
    rcases hσ c.arc2 with h' | h' <;> simp [crossingSign, h, he, h']

lemma mixedSign (s : TangleState) (σ : Bool → ℤ) (c : Crossing)
    (hc : isSelfCrossing s c = false) :
    crossingSign s σ c = σ false * σ true * crossingSign s (fun _ => 1) c := by
  simp [isSelfCrossing] at hc
  rcases hc with ⟨hs, hn⟩
  cases ha : c.arc1 <;> cases hb : c.arc2 <;>
    simp_all [crossingSign] <;> ring

lemma splitWrithe (w : List Step) (σ : Bool → ℤ) (hσ : ∀ b, σ b = 1 ∨ σ b = -1) :
    taitWrithe w σ = selfWrithe w + mixedWrithe w σ := by
  let s := buildTangle w
  have h := List.sum_map_filter_add_sum_map_filter_not
    (fun c => isSelfCrossing s c = true) (crossingSign s σ) s.crossings
  have he : (s.crossings.filter (isSelfCrossing s)).map (crossingSign s σ) =
      (s.crossings.filter (isSelfCrossing s)).map (crossingSign s (fun _ => 1)) :=
    List.map_congr_left fun c hc => selfSign s σ hσ c (List.mem_filter.mp hc).2
  simp [he] at h
  exact h.symm

lemma mixedFactor (w : List Step) (σ : Bool → ℤ) :
    mixedWrithe w σ = σ false * σ true * mixedWrithe w (fun _ => 1) := by
  unfold mixedWrithe
  dsimp only
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  apply mixedSign
  simpa using (List.mem_filter.mp hc).2

end TangleProof

open TangleProof

theorem OMA.solution : type_of% @OMA.S_mo_509245.main := by
  intro w
  have hw : whiteRegions w = countR w + 1 := white w .horiz 0 (by decide)
  have hb : blackRegions w = countL w + 1 := black w 0
  have hd : checkerboardDiff w = (countR w : ℤ) - countL w := by
    simp [checkerboardDiff, hw, hb]
  refine ⟨⟨hw, hb⟩, ?_, ?_⟩
  · intro σ hσ
    rw [stasiakValue, hd, splitWrithe w σ hσ]
    ring
  · have val (σ : Bool → ℤ) (hσ : ∀ b, σ b = 1 ∨ σ b = -1) :
        stasiakValue w σ = 7 * (selfWrithe w +
          σ false * σ true * mixedWrithe w (fun _ => 1)) + 3 * checkerboardDiff w := by
      rw [stasiakValue, splitWrithe w σ hσ, mixedFactor w σ]
    unfold meanStasiak
    rw [val (fun _ => 1) (by decide), val (fun b => if b then -1 else 1) (by decide),
        val (fun b => if b then 1 else -1) (by decide), val (fun _ => -1) (by decide), hd]
    norm_num
    ring
