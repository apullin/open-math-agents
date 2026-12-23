import OMAStatements.S_arxiv_2201_06132

-- Problem: arxiv-2201.06132
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2201_06132

namespace DepthProof

variable {V : Type} [LinearOrder V] {t : V → V → EReal} {f : V → EReal} {g : V}
  {Z : Set V} {a b x y : V} {m : EReal}

lemma order_le (t : V → V → EReal) (hx : x ∈ Z) (hy : y ∈ Z) :
    zoneOrder t Z ≤ t x y :=
  sInf_le ⟨x, hx, y, hy, rfl⟩

variable (symmT : ∀ a b, t a b = t b a)
  (tri : ∀ a b c, min (t a b) (t b c) ≤ t a c)
  (seg : ∀ a b c, a ≤ b → b ≤ c → t a c = min (t a b) (t b c))

include symmT tri in
lemma radial_lower (h : ∀ x ∈ Z, m ≤ t g x) : m ≤ zoneOrder t Z := by
  apply le_sInf
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact (le_min ((symmT g u) ▸ h u hu : m ≤ t u g) (h v hv)).trans (tri u g v)

include symmT tri in
lemma radial_attain (hg : g ∈ Z) (hc : IsClosedZone t Z) :
    ∃ x ∈ Z, t g x = zoneOrder t Z := by
  have pair : ∃ u ∈ Z, ∃ v ∈ Z, t u v = zoneOrder t Z := by
    rcases hc with ⟨u, rfl⟩ | h
    · refine ⟨u, rfl, u, rfl, le_antisymm ?_ (order_le t (Z := {u}) rfl rfl)⟩
      apply le_sInf
      simp
    · exact h
  obtain ⟨u, hu, v, hv, huv⟩ := pair
  have h := (tri u g v).trans_eq huv
  rw [symmT u g, min_le_iff] at h
  rcases h with h | h
  · exact ⟨u, hu, le_antisymm h (order_le t hg hu)⟩
  · exact ⟨v, hv, le_antisymm h (order_le t hg hv)⟩

lemma left_mem : x ∈ widthZone f {u | u ≤ g} g ↔
    x ≤ g ∧ ∀ z ∈ Set.Icc x g, f z = f g := by
  simp only [widthZone, Set.mem_setOf_eq]
  exact and_congr_right fun h => by rw [min_eq_right h, max_eq_left h]

lemma right_mem : x ∈ widthZone f {u | g ≤ u} g ↔
    g ≤ x ∧ ∀ z ∈ Set.Icc g x, f z = f g := by
  simp only [widthZone, Set.mem_setOf_eq]
  exact and_congr_right fun h => by rw [min_eq_left h, max_eq_right h]

include symmT tri in
lemma width_order (hl : g ∈ widthZone f {u | u ≤ g} g)
    (hr : g ∈ widthZone f {u | g ≤ u} g)
    (cl : IsClosedZone t (widthZone f {u | u ≤ g} g))
    (cr : IsClosedZone t (widthZone f {u | g ≤ u} g)) :
    zoneOrder t (widthZone f Set.univ g) =
    min (zoneOrder t (widthZone f {u | u ≤ g} g)) (zoneOrder t (widthZone f {u | g ≤ u} g)) := by
  obtain ⟨a, ha, ea⟩ := radial_attain symmT tri hl cl
  obtain ⟨b, hb, eb⟩ := radial_attain symmT tri hr cr
  have hg : g ∈ widthZone f Set.univ g := ⟨trivial, hl.2⟩
  apply le_antisymm
  · rw [← ea, ← eb]
    exact le_min (order_le t hg ⟨trivial, ha.2⟩) (order_le t hg ⟨trivial, hb.2⟩)
  · apply radial_lower symmT tri (g := g)
    intro x hx
    rcases le_total x g with h | h
    · exact min_le_of_left_le (order_le t hl ⟨h, hx.2⟩)
    · exact min_le_of_right_le (order_le t hr ⟨h, hx.2⟩)

-- A generic point meets both ends at the order of the whole interval.
include symmT seg in
lemma contacts (h : IsGenericIn t a b x) : t a x = t a b ∧ t x b = t a b := by
  have e := (symmT a x).trans h.2.2.2
  rw [seg a x b h.2.1 h.2.2.1, e, min_self]
  exact ⟨rfl, rfl⟩

include symmT tri seg in
lemma close_generic (hg : IsGenericIn t a b g) (hx : t a b < t g x) :
    IsGenericIn t a b x := by
  obtain ⟨ea, eb⟩ := contacts symmT seg hg
  have ax : a ≤ x := by
    by_contra! h
    rw [symmT g x, seg x a g h.le hg.2.1, ea] at hx
    exact (not_lt_of_ge (min_le_right _ _)) hx
  have xb : x ≤ b := by
    by_contra! h
    rw [seg g b x hg.2.2.1 h.le, eb] at hx
    exact (not_lt_of_ge (min_le_left _ _)) hx
  have ha := tri a g x
  have hb := tri x g b
  rw [ea, min_eq_left hx.le] at ha
  rw [symmT x g, eb, min_eq_right hx.le] at hb
  refine ⟨hg.1, ax, xb, ?_⟩
  rw [symmT x a]
  have e := tri a x g
  have d := tri g x b
  rw [symmT x g, ea, min_le_iff] at e
  rw [eb, min_le_iff] at d
  exact (le_antisymm (e.resolve_right hx.not_ge) ha).trans
    (le_antisymm (d.resolve_left hx.not_ge) hb).symm

noncomputable def level (t : V → V → EReal) (f : V → EReal) (g : V) :=
  max (zoneOrder t (widthZone f {u | u ≤ g} g)) (zoneOrder t (widthZone f {u | g ≤ u} g))

lemma center_left (f : V → EReal) (g : V) : g ∈ widthZone f {u | u ≤ g} g :=
  left_mem.mpr ⟨le_rfl, by simp⟩

lemma center_right (f : V → EReal) (g : V) : g ∈ widthZone f {u | g ≤ u} g :=
  right_mem.mpr ⟨le_rfl, by simp⟩

structure Frame (t : V → V → EReal) (f : V → EReal) (g a b : V) : Prop where
  flat : ∀ z ∈ Set.Icc a b, f z = f g
  center : IsGenericIn t a b g

include symmT seg in
lemma frame_bound (h : Frame t f g a b) : level t f g ≤ t a b := by
  obtain ⟨ea, eb⟩ := contacts symmT seg h.center
  obtain ⟨_, ha, hb, _⟩ := h.center
  apply max_le
  · rw [← ea]
    exact order_le t (left_mem.mpr ⟨ha, fun z hz =>
      h.flat z ⟨hz.1, hz.2.trans hb⟩⟩) (center_left f g)
  · rw [← eb]
    exact order_le t (center_right f g) (right_mem.mpr ⟨hb, fun z hz =>
      h.flat z ⟨ha.trans hz.1, hz.2⟩⟩)

include symmT tri seg in
lemma common_bound (hg : IsGenericIn t a b g) (hx : IsGenericIn t a b x) :
    t a b ≤ t g x := by
  have h := tri g a x
  rwa [symmT g a, (contacts symmT seg hg).1, (contacts symmT seg hx).1, min_self] at h

include symmT tri seg in
lemma depth_bound (diag : ∀ u, t u u = ⊤) (hx : x ∈ depthZone t f g) :
    level t f g ≤ t g x := by
  rcases hx with hx | ⟨a, b, hf, hg, hx⟩
  · rw [Set.mem_singleton_iff.mp hx, diag]
    exact le_top
  · exact (frame_bound symmT seg (show Frame t f g a b from ⟨hf, hg⟩)).trans
      (common_bound symmT tri seg hg hx)

include symmT tri seg in
lemma normalize_frame (h : Frame t f g a b) (he : t a b = level t f g)
    (hx : x ∈ depthZone t f g) :
    ∃ c d, Frame t f g c d ∧ t c d = level t f g ∧ IsGenericIn t c d x := by
  rcases hx with hx | ⟨c, d, hf, hg, hx⟩
  · rw [Set.mem_singleton_iff.mp hx]
    exact ⟨a, b, h, he, h.center⟩
  have k : Frame t f g c d := ⟨hf, hg⟩
  rcases (frame_bound symmT seg k).eq_or_lt with e | e
  · exact ⟨c, d, k, e.symm, hx⟩
  · exact ⟨a, b, h, he, close_generic symmT tri seg h.center
      (he.trans_lt (e.trans_le (common_bound symmT tri seg hg hx)))⟩

variable (diag : ∀ u, t u u = ⊤)
  (iv : ∀ a b : V, ∀ r : ℝ, a < b → t a b < (r : EReal) →
    (∃ c : V, a < c ∧ c < b ∧ t a c = (r : EReal)) ∧
    (∃ d : V, a < d ∧ d < b ∧ t d b = (r : EReal)))

include symmT tri seg diag iv in
lemma base_frame (nn : ∀ a b, 0 ≤ t a b)
    (cl : IsClosedZone t (widthZone f {u | u ≤ g} g))
    (cr : IsClosedZone t (widthZone f {u | g ≤ u} g))
    (fin : level t f g < ⊤) :
    ∃ a b, Frame t f g a b ∧ t a b = level t f g := by
  obtain ⟨l, hl, el⟩ := radial_attain symmT tri (center_left f g) cl
  obtain ⟨r, hr, er⟩ := radial_attain symmT tri (center_right f g) cr
  rw [symmT g l] at el
  obtain ⟨lg, fl⟩ := left_mem.mp hl
  obtain ⟨gr, fr⟩ := right_mem.mp hr
  let m := level t f g
  have lm : t l g ≤ m := el.trans_le (le_max_left _ _)
  have rm : t g r ≤ m := er.trans_le (le_max_right _ _)
  have realM : (m.toReal : EReal) = m :=
    EReal.coe_toReal fin.ne (EReal.bot_lt_zero.trans_le ((nn l g).trans lm)).ne'
  have strict : ∀ u v, u ≤ v → t u v ≤ m → u < v := by
    intro u v huv ht
    exact huv.lt_of_ne fun e => (ht.trans_lt fin).ne (e ▸ diag u)
  have left : ∃ a, l ≤ a ∧ a < g ∧ t a g = m := by
    rcases lm.eq_or_lt with h | h
    · exact ⟨l, le_rfl, strict l g lg lm, h⟩
    obtain ⟨d, ld, dg, hd⟩ := (iv l g m.toReal (strict l g lg lm) (h.trans_eq realM.symm)).2
    exact ⟨d, ld.le, dg, hd.trans realM⟩
  have right : ∃ b, g < b ∧ b ≤ r ∧ t g b = m := by
    rcases rm.eq_or_lt with h | h
    · exact ⟨r, strict g r gr rm, le_rfl, h⟩
    obtain ⟨c, gc, cr', hc⟩ := (iv g r m.toReal (strict g r gr rm) (h.trans_eq realM.symm)).1
    exact ⟨c, gc, cr'.le, hc.trans realM⟩
  obtain ⟨a, la, ag, ea⟩ := left
  obtain ⟨b, gb, br, eb⟩ := right
  refine ⟨a, b, ⟨?_, ag.trans gb, ag.le, gb.le, (symmT g a).trans (ea.trans eb.symm)⟩, ?_⟩
  · intro z hz
    rcases le_total z g with h | h
    · exact fl z ⟨la.trans hz.1, h⟩
    · exact fr z ⟨h, hz.2.trans br⟩
  · rw [seg a g b ag.le gb.le, ea, eb, min_self]

include symmT seg in
lemma span_generic {z : V} (hab : a < b) (ax : a ≤ x) (xz : x ≤ z)
    (zy : z ≤ y) (yb : y ≤ b) (ea : t a x = m) (eb : t y b = m) (lo : m ≤ t a b) :
    IsGenericIn t a b z := by
  have az := ax.trans xz
  have zb := zy.trans yb
  rw [seg a z b az zb, le_min_iff] at lo
  have l : t a z ≤ m := by rw [seg a x z ax xz, ea]; exact min_le_left _ _
  have r : t z b ≤ m := by rw [seg z y b zy yb, eb]; exact min_le_right _ _
  exact ⟨hab, az, zb, (symmT z a).trans
    ((le_antisymm l lo.1).trans (le_antisymm r lo.2).symm)⟩

include symmT tri seg diag in
lemma shared_frame (h : Frame t f g a b) (he : t a b = level t f g)
    (fin : level t f g < ⊤) (hx : x ∈ depthZone t f g) (hy : y ∈ depthZone t f g) (xy : x ≤ y) :
    ∃ l r, Frame t f g l r ∧ t l r = level t f g ∧
      ∀ z ∈ Set.Icc x y, IsGenericIn t l r z := by
  obtain ⟨l, u, p, ep, px⟩ := normalize_frame symmT tri seg h he hx
  obtain ⟨v, r, q, eq, qy⟩ := normalize_frame symmT tri seg h he hy
  have lg := p.center.2.1
  have gr := q.center.2.2.1
  have el := (contacts symmT seg p.center).1.trans ep
  have er := (contacts symmT seg q.center).2.trans eq
  have lr : l < r := by
    apply (lg.trans gr).lt_of_ne
    intro e
    have eu : l = g := le_antisymm lg (gr.trans_eq e.symm)
    exact (el.trans_lt fin).ne (eu ▸ diag l)
  have order : t l r = level t f g := by rw [seg l g r lg gr, el, er, min_self]
  refine ⟨l, r, ⟨?_, lr, lg, gr, (symmT g l).trans (el.trans er.symm)⟩, order, ?_⟩
  · intro z hz
    rcases le_total z g with hz' | hz'
    · exact p.flat z ⟨hz.1, hz'.trans p.center.2.2.1⟩
    · exact q.flat z ⟨q.center.2.1.trans hz', hz.2⟩
  · intro z hz
    exact span_generic symmT seg lr px.2.1 hz.1 hz.2 qy.2.2.1
      ((contacts symmT seg px).1.trans ep) ((contacts symmT seg qy).2.trans eq) order.ge

variable (splitT : ∀ a b : V, a < b → t a b < ⊤ →
    ∃ c : V, a < c ∧ c < b ∧ t a c = t a b ∧ t c b = t a b)

include symmT seg diag splitT in
lemma split_left (p : Frame t f g a b) (px : IsGenericIn t a b x)
    (fin : t a b < ⊤) : ∃ c ∈ depthZone t f g, c < x ∧ t c x = t a b := by
  have e := (contacts symmT seg px).1
  have ax := px.2.1.lt_of_ne fun h => (e.trans_lt fin).ne (h ▸ diag a)
  obtain ⟨c, ac, cx, e₁, e₂⟩ := splitT a x ax (e.trans_lt fin)
  refine ⟨c, Or.inr ⟨a, b, p.flat, p.center, p.center.1, ac.le,
    cx.le.trans px.2.2.1, ?_⟩, cx, e₂.trans e⟩
  rw [symmT c a, seg c x b cx.le px.2.2.1, e₁, e₂, e, (contacts symmT seg px).2, min_self]

include symmT seg diag splitT in
lemma split_right (p : Frame t f g a b) (px : IsGenericIn t a b x)
    (fin : t a b < ⊤) : ∃ d ∈ depthZone t f g, x < d ∧ t x d = t a b := by
  have e := (contacts symmT seg px).2
  have xb := px.2.2.1.lt_of_ne fun h => (e.trans_lt fin).ne (h ▸ diag x)
  obtain ⟨d, xd, db, e₁, e₂⟩ := splitT x b xb (e.trans_lt fin)
  refine ⟨d, Or.inr ⟨a, b, p.flat, p.center, p.center.1, px.2.1.trans xd.le,
    db.le, ?_⟩, xd, e₁.trans e⟩
  rw [symmT d a, seg a x d px.2.1 xd.le, e₁, e₂, e, (contacts symmT seg px).1, min_self]

include symmT tri seg diag splitT in
lemma finite_depth (p : Frame t f g a b) (e : t a b = level t f g)
    (fin : level t f g < ⊤) :
    zoneOrder t (depthZone t f g) = level t f g ∧
    IsZone (depthZone t f g) ∧ IsClosedZone t (depthZone t f g) ∧
    IsPerfectZone t (depthZone t f g) := by
  have hg : g ∈ depthZone t f g := Or.inl rfl
  have low : level t f g ≤ zoneOrder t (depthZone t f g) :=
    radial_lower symmT tri (g := g) fun _ h => depth_bound symmT tri seg diag h
  obtain ⟨w, hw, _, ew⟩ := split_left symmT seg diag splitT p p.center (e.trans_lt fin)
  have ord := le_antisymm ((order_le t hw hg).trans_eq (ew.trans e)) low
  have zone : IsZone (depthZone t f g) := by
    refine ⟨⟨g, hg⟩, ?_⟩
    intro x hx y hy z xz zy
    obtain ⟨l, r, h, _, hz⟩ := shared_frame symmT tri seg diag p e fin hx hy (xz.trans zy)
    exact Or.inr ⟨l, r, h.flat, h.center, hz z ⟨xz, zy⟩⟩
  refine ⟨ord, zone, Or.inr ⟨w, hw, g, hg, (ew.trans e).trans ord.symm⟩, Or.inr ?_⟩
  have ordered : ∀ x ∈ depthZone t f g, ∀ y ∈ depthZone t f g, x ≤ y →
      ∃ c d, Set.Icc c d ⊆ depthZone t f g ∧ IsGenericIn t c d x ∧ IsGenericIn t c d y := by
    intro x hx y hy xy
    obtain ⟨l, r, h, k, hz⟩ := shared_frame symmT tri seg diag p e fin hx hy xy
    obtain ⟨c, hc, cx, ec⟩ := split_left symmT seg diag splitT h (hz x ⟨le_rfl, xy⟩) (k.trans_lt fin)
    obtain ⟨d, hd, yd, ed⟩ := split_right symmT seg diag splitT h (hz y ⟨xy, le_rfl⟩) (k.trans_lt fin)
    have cd := (cx.trans_le xy).trans yd
    have bound := low.trans (order_le t hc hd)
    have inside : ∀ z ∈ Set.Icc x y, IsGenericIn t c d z := fun _ h' =>
      span_generic symmT seg cd cx.le h'.1 h'.2 yd.le (ec.trans k) (ed.trans k) bound
    exact ⟨c, d, fun z hz' => zone.2 c hc d hd z hz'.1 hz'.2,
      inside x ⟨le_rfl, xy⟩, inside y ⟨xy, le_rfl⟩⟩
  intro x hx y hy
  rcases le_total x y with h | h
  · exact ordered x hx y hy h
  · obtain ⟨c, d, sub, gy, gx⟩ := ordered y hy x hx h
    exact ⟨c, d, sub, gx, gy⟩

include symmT tri seg diag in
lemma top_depth (sep : ∀ a b, t a b = ⊤ → a = b) (inf : level t f g = ⊤) :
    zoneOrder t (depthZone t f g) = level t f g ∧
    IsZone (depthZone t f g) ∧ IsClosedZone t (depthZone t f g) ∧
    IsPerfectZone t (depthZone t f g) := by
  have low : level t f g ≤ zoneOrder t (depthZone t f g) :=
    radial_lower symmT tri (g := g) fun _ h => depth_bound symmT tri seg diag h
  have sing : depthZone t f g = {g} := by
    ext x
    constructor
    · intro hx
      exact (sep g x (top_unique (inf.ge.trans (depth_bound symmT tri seg diag hx)))).symm
    · exact Or.inl
  refine ⟨le_antisymm (le_top.trans inf.ge) low, ?_, Or.inl ⟨g, sing⟩, Or.inl ⟨g, sing⟩⟩
  rw [sing]
  refine ⟨⟨g, rfl⟩, ?_⟩
  simp only [Set.mem_singleton_iff]
  rintro _ rfl _ rfl z h k
  exact le_antisymm k h

lemma dichotomy {l r u v : EReal} (hu : u = min l r) (hv : v = max l r) :
    (l = r ∧ v = u) ∨ (v = max l r ∧ u < v) := by
  rw [hu, hv]
  rcases lt_trichotomy l r with h | h | h
  · exact Or.inr ⟨rfl, (min_le_left _ _).trans_lt (h.trans_le (le_max_right _ _))⟩
  · exact Or.inl ⟨h, by simp [h]⟩
  · exact Or.inr ⟨rfl, (min_le_right _ _).trans_lt (h.trans_le (le_max_left _ _))⟩

end DepthProof

open DepthProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06132.main := by
  intro V inst t f g nn diag sep symmT tri seg iv splitT cl cr
  have full := width_order symmT tri (center_left f g) (center_right f g) cl cr
  suffices h : zoneOrder t (depthZone t f g) = level t f g ∧
      IsZone (depthZone t f g) ∧ IsClosedZone t (depthZone t f g) ∧
      IsPerfectZone t (depthZone t f g) from ⟨dichotomy full h.1, h.2⟩
  rcases eq_or_lt_of_le (show level t f g ≤ ⊤ from le_top) with h | h
  · exact top_depth symmT tri seg diag sep h
  · obtain ⟨a, b, p, e⟩ := base_frame symmT tri seg diag iv nn cl cr h
    exact finite_depth symmT tri seg diag splitT p e h

