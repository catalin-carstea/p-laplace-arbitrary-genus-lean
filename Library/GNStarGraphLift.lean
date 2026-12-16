import GNStarGraphCapture

/-!
# Star graphs over a proper map, II: lifting the rays of a star

Let `F : X → ℂ` be continuous, open and proper with finite fibres, `s` a finite set of tips and
`c₀ ∉ s` a centre whose rays meet only at `c₀`, and suppose `F` is injective near every point
not over `s` (`StarSetup F s c₀`). Then `F` is a covering over `ℂ \ s`, and for every tip `c` and
every point `x` over `c₀`:

* `StarSetup.liftCurve`: the unique continuous lift `ℝ → X` of the flat ray `starSeg c₀ c`
  starting at `x`; it is constant `x` on `t ≤ 0` and constant (its endpoint `liftEnd`, a point
  over `c`) on `t ≥ 1`. The endpoint exists by properness and finiteness of the fibre over `c`
  (`exists_tendsto_nhdsLT_of_proper`).
* `StarSetup.liftPath`: the lift as a `Path x (liftEnd …)`, with `extend = liftCurve`.
* `StarSetup.eq_of_liftCurve_eq`: two lifts of the same ray that meet before the tip start at
  the same point.
* `StarSetup.exists_liftCurve_eq`: every point over the open ray lies on a lift;
  `StarSetup.exists_liftEnd_eq`: every point over a tip is the endpoint of a lift.
-/

noncomputable section
open Set Function Topology Filter

namespace PLaplaceGenus.GNIntegrate

section Limit

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Limits of curves under a proper map with a finite fibre.** A curve on `[.., 1)` whose image
under a continuous proper `F` tends to `c`, with `F⁻¹{c}` finite, converges as `t → 1⁻`. -/
theorem exists_tendsto_nhdsLT_of_proper {F : X → ℂ} (hFc : Continuous F)
    (hFp : ∀ L, IsCompact L → IsCompact (F ⁻¹' L)) {c : ℂ} (hfin : (F ⁻¹' {c}).Finite)
    {g : ℝ → X} (hg : ContinuousOn g (Iio 1)) (hgc : Tendsto (F ∘ g) (𝓝[<] (1 : ℝ)) (𝓝 c)) :
    ∃ p, F p = c ∧ Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 p) := by
  set l : Filter ℝ := 𝓝[<] (1 : ℝ)
  set K : Set X := F ⁻¹' Metric.closedBall c 1
  have hK : IsCompact K := hFp _ (isCompact_closedBall c 1)
  have hev : ∀ᶠ t in l, g t ∈ K := hgc.eventually (Metric.closedBall_mem_nhds c one_pos)
  have hcl : ∀ l' ≤ l, ∀ y, ClusterPt y (map g l') → F y = c := by
    intro l' hl' y hy
    have h1 := hy.map hFc.continuousAt (tendsto_map'_iff.mpr (hgc.mono_left hl'))
    by_contra hne
    rw [clusterPt_iff_not_disjoint] at h1
    exact h1 (disjoint_nhds_nhds.mpr hne)
  obtain ⟨p, -, hp⟩ := hK.exists_clusterPt (f := map g l) (le_principal_iff.mpr hev)
  refine ⟨p, hcl l le_rfl p hp, ?_⟩
  set Q : Set X := F ⁻¹' {c} \ {p}
  have hQ : IsCompact Q := (hfin.subset sdiff_subset).isCompact
  obtain ⟨W₁, V, hW₁o, hVo, hpW₁, hQV, hWV⟩ := SeparatedNhds.of_isCompact_isCompact
    isCompact_singleton hQ (disjoint_singleton_left.mpr fun h => h.2 rfl)
  rw [tendsto_nhds]
  intro W₀ hW₀ hpW₀
  set W := W₀ ∩ W₁
  have hWo : IsOpen W := hW₀.inter hW₁o
  have hpW : p ∈ W := ⟨hpW₀, hpW₁ rfl⟩
  have hWV' : Disjoint W V := hWV.mono_left inter_subset_right
  have hev2 : ∀ᶠ t in l, g t ∈ W ∪ V := by
    by_contra hne
    rw [not_eventually] at hne
    set l' := l ⊓ 𝓟 {t | ¬ g t ∈ W ∪ V}
    have : NeBot l' := frequently_iff_neBot.mp hne
    have hK' : IsCompact (K \ (W ∪ V)) := hK.diff (hWo.union hVo)
    have hle : map g l' ≤ 𝓟 (K \ (W ∪ V)) := by
      rw [le_principal_iff, mem_map]
      filter_upwards [hev.filter_mono inf_le_left,
        mem_inf_of_right (mem_principal_self {t | ¬ g t ∈ W ∪ V})] with t h1 h2 using ⟨h1, h2⟩
    obtain ⟨y, ⟨-, hyWV⟩, hy⟩ := hK'.exists_clusterPt hle
    have hFy := hcl l' inf_le_left y hy
    by_cases hyp : y = p
    · exact hyWV (Or.inl (hyp ▸ hpW))
    · exact hyWV (Or.inr (hQV ⟨hFy, hyp⟩))
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp hev2
  have hpre : IsPreconnected (g '' Ioo δ 1) :=
    isPreconnected_Ioo.image g (hg.mono Ioo_subset_Iio_self)
  have himg : g '' Ioo δ 1 ⊆ W ∪ V := image_subset_iff.mpr hsub
  rcases hpre.subset_or_subset hWo hVo hWV' himg with hW | hV
  · filter_upwards [Ioo_mem_nhdsLT hδ] with t ht using (hW ⟨t, ht, rfl⟩).1
  · exfalso
    rw [clusterPt_iff_not_disjoint] at hp
    apply hp
    rw [Filter.disjoint_iff]
    exact ⟨W₁, hW₁o.mem_nhds (hpW₁ rfl), V,
      mem_map.mpr (mem_of_superset (Ioo_mem_nhdsLT hδ) fun t ht => hV ⟨t, ht, rfl⟩), hWV⟩

end Limit

section Lift

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The standing hypotheses on a map and a star: `F` continuous, open, proper, with finite
fibres, injective near every point not over the tips `s`; the centre `c₀` is not a tip and the
rays meet only at `c₀`. -/
structure StarSetup (F : X → ℂ) (s : Finset ℂ) (c₀ : ℂ) : Prop where
  cont : Continuous F
  isOpenMap : IsOpenMap F
  proper : ∀ L, IsCompact L → IsCompact (F ⁻¹' L)
  finite : ∀ w : ℂ, (F ⁻¹' {w}).Finite
  center : c₀ ∉ s
  locInj : ∀ q, F q ∉ (s : Set ℂ) → ∃ U ∈ 𝓝 q, InjOn F U
  rays : StarRaysDisjoint s c₀

instance : SimplyConnectedSpace (Iio (1 : ℝ)) := by
  have := (convex_Iio (1 : ℝ)).contractibleSpace nonempty_Iio
  infer_instance

instance : LocallyPathConnectedSpace (Iio (1 : ℝ)) := isOpen_Iio.locallyPathConnectedSpace

/-- The flat ray before its tip. -/
def segIio (c₀ c : ℂ) : C(Iio (1 : ℝ), ℂ) :=
  ⟨fun t => starSeg c₀ c t, (continuous_starSeg c₀ c).comp continuous_subtype_val⟩

namespace StarSetup

variable {F : X → ℂ} {s : Finset ℂ} {c₀ : ℂ} (h : StarSetup F s c₀)
include h

theorem isCoveringMapOn : IsCoveringMapOn F (↑s : Set ℂ)ᶜ :=
  isCoveringMapOn_of_locInj h.cont h.isOpenMap h.proper (B := (s : Set ℂ)) h.locInj
    s.finite_toSet.isClosed.isOpen_compl disjoint_compl_left

theorem existsUnique_lift {c : ℂ} (hc : c ∈ s) (a₀ : Iio (1 : ℝ)) {e₀ : X}
    (he : F e₀ = segIio c₀ c a₀) :
    ∃! ℓ : C(Iio (1 : ℝ), X), ℓ a₀ = e₀ ∧ F ∘ ℓ = segIio c₀ c :=
  h.isCoveringMapOn.existsUnique_continuousMap_lifts (segIio c₀ c) he
    fun t => starSeg_notMem s c₀ h.center h.rays hc t.2

/-- The zero parameter, before the tip. -/
def zeroIio : Iio (1 : ℝ) := ⟨0, by norm_num⟩

/-- The lift of the open ray starting at a point over the centre. -/
def liftIio {c : ℂ} (hc : c ∈ s) (x : X) (hx : F x = c₀) : C(Iio (1 : ℝ), X) :=
  (h.existsUnique_lift hc zeroIio (e₀ := x) (by
    change F x = starSeg c₀ c 0
    rw [hx, starSeg_zero])).exists.choose

variable {c : ℂ} (hc : c ∈ s) (x : X) (hx : F x = c₀)

theorem liftIio_zero : h.liftIio hc x hx zeroIio = x :=
  (h.existsUnique_lift hc zeroIio (e₀ := x) (by
    change F x = starSeg c₀ c 0
    rw [hx, starSeg_zero])).exists.choose_spec.1

theorem comp_liftIio : F ∘ h.liftIio hc x hx = segIio c₀ c :=
  (h.existsUnique_lift hc zeroIio (e₀ := x) (by
    change F x = starSeg c₀ c 0
    rw [hx, starSeg_zero])).exists.choose_spec.2

theorem F_liftIio (t : Iio (1 : ℝ)) : F (h.liftIio hc x hx t) = starSeg c₀ c t :=
  congrFun (h.comp_liftIio hc x hx) t

theorem eq_liftIio {ℓ : C(Iio (1 : ℝ), X)} (a₀ : Iio (1 : ℝ))
    (ha : ℓ a₀ = h.liftIio hc x hx a₀) (hℓ : F ∘ ℓ = segIio c₀ c) : ℓ = h.liftIio hc x hx :=
  (h.existsUnique_lift hc a₀ (e₀ := h.liftIio hc x hx a₀) (h.F_liftIio hc x hx a₀)).unique
    ⟨ha, hℓ⟩ ⟨rfl, h.comp_liftIio hc x hx⟩

theorem liftIio_of_nonpos (t : Iio (1 : ℝ)) (ht : (t : ℝ) ≤ 0) : h.liftIio hc x hx t = x := by
  set m : C(Iio (1 : ℝ), Iio (1 : ℝ)) :=
    ⟨fun u => ⟨max (u : ℝ) 0, show max (u : ℝ) 0 < 1 from max_lt u.2 (by norm_num)⟩,
      (continuous_subtype_val.max continuous_const).subtype_mk _⟩
  have hm : (h.liftIio hc x hx).comp m = h.liftIio hc x hx := by
    refine h.eq_liftIio hc x hx zeroIio ?_ ?_
    · simp [m, zeroIio]
    · funext u
      change F (h.liftIio hc x hx (m u)) = starSeg c₀ c u
      rw [h.F_liftIio]
      change starSeg c₀ c (max (u : ℝ) 0) = starSeg c₀ c u
      rcases le_total (u : ℝ) 0 with hu | hu
      · rw [max_eq_right hu, starSeg_zero, starSeg_of_nonpos c₀ c hu]
      · rw [max_eq_left hu]
  have := congrArg (fun ℓ : C(Iio (1 : ℝ), X) => ℓ t) hm
  simp only [ContinuousMap.comp_apply] at this
  rw [← this]
  have hmt : m t = zeroIio := Subtype.ext (by simp [m, zeroIio, ht])
  rw [hmt, h.liftIio_zero]

/-- The raw curve: the lift before the tip, junk after. -/
def rawCurve (t : ℝ) : X := if ht : t < 1 then h.liftIio hc x hx ⟨t, ht⟩ else x

theorem continuousOn_rawCurve : ContinuousOn (h.rawCurve hc x hx) (Iio 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (Iio (1 : ℝ)).domRestrict (h.rawCurve hc x hx) = h.liftIio hc x hx := by
    funext t
    simp [rawCurve, show (t : ℝ) < 1 from t.2]
  rw [this]
  exact (h.liftIio hc x hx).continuous

theorem exists_endpoint : ∃ p, F p = c ∧
    Tendsto (h.rawCurve hc x hx) (𝓝[<] (1 : ℝ)) (𝓝 p) := by
  refine exists_tendsto_nhdsLT_of_proper h.cont h.proper (h.finite c)
    (h.continuousOn_rawCurve hc x hx) ?_
  have h1 : Tendsto (starSeg c₀ c) (𝓝[<] (1 : ℝ)) (𝓝 c) := by
    have := ((continuous_starSeg c₀ c).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [starSeg_one] at this
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [comp_apply, rawCurve, show t < 1 from ht, dite_true]
  exact (h.F_liftIio hc x hx ⟨t, ht⟩).symm

/-- The endpoint of the lift, a point over the tip. -/
def liftEnd : X := (h.exists_endpoint hc x hx).choose

theorem F_liftEnd : F (h.liftEnd hc x hx) = c := (h.exists_endpoint hc x hx).choose_spec.1

theorem tendsto_rawCurve : Tendsto (h.rawCurve hc x hx) (𝓝[<] (1 : ℝ)) (𝓝 (h.liftEnd hc x hx)) :=
  (h.exists_endpoint hc x hx).choose_spec.2

/-- **The lift of the flat ray `[c₀, c]` starting at `x`.** -/
def liftCurve (t : ℝ) : X := if ht : t < 1 then h.liftIio hc x hx ⟨t, ht⟩ else h.liftEnd hc x hx

theorem liftCurve_of_lt {t : ℝ} (ht : t < 1) :
    h.liftCurve hc x hx t = h.liftIio hc x hx ⟨t, ht⟩ := by
  simp [liftCurve, ht]

theorem liftCurve_of_one_le {t : ℝ} (ht : 1 ≤ t) : h.liftCurve hc x hx t = h.liftEnd hc x hx := by
  simp [liftCurve, not_lt.mpr ht]

theorem liftCurve_of_nonpos {t : ℝ} (ht : t ≤ 0) : h.liftCurve hc x hx t = x := by
  rw [h.liftCurve_of_lt hc x hx (by linarith), h.liftIio_of_nonpos hc x hx _ ht]

theorem F_liftCurve (t : ℝ) : F (h.liftCurve hc x hx t) = starSeg c₀ c t := by
  by_cases ht : t < 1
  · rw [h.liftCurve_of_lt hc x hx ht, h.F_liftIio]
  · rw [h.liftCurve_of_one_le hc x hx (not_lt.mp ht), h.F_liftEnd,
      starSeg_of_one_le c₀ c (not_lt.mp ht)]

theorem continuous_liftCurve : Continuous (h.liftCurve hc x hx) := by
  have hEq : EqOn (h.liftCurve hc x hx) (h.rawCurve hc x hx) (Iio 1) := fun t ht => by
    simp [liftCurve, rawCurve, show t < 1 from ht]
  have hon : ContinuousOn (h.liftCurve hc x hx) (Iio 1) :=
    (h.continuousOn_rawCurve hc x hx).congr hEq
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · exact hon.continuousAt (Iio_mem_nhds ht)
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt,
        h.liftCurve_of_one_le hc x hx le_rfl]
      exact (h.tendsto_rawCurve hc x hx).congr' (eventuallyEq_nhdsWithin_of_eqOn hEq).symm
    · refine (continuousWithinAt_const (b := h.liftEnd hc x hx)).congr (fun u hu => ?_) ?_
      · exact h.liftCurve_of_one_le hc x hx hu
      · exact h.liftCurve_of_one_le hc x hx le_rfl
  · refine continuousAt_const.congr (f := fun _ => h.liftEnd hc x hx) ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact (h.liftCurve_of_one_le hc x hx (le_of_lt hu)).symm

/-- **The lift as a path.** -/
def liftPath : Path x (h.liftEnd hc x hx) where
  toFun u := h.liftCurve hc x hx u
  continuous_toFun := (h.continuous_liftCurve hc x hx).comp continuous_subtype_val
  source' := h.liftCurve_of_nonpos hc x hx le_rfl
  target' := h.liftCurve_of_one_le hc x hx le_rfl

theorem liftPath_apply (u : unitInterval) : h.liftPath hc x hx u = h.liftCurve hc x hx u := rfl

theorem liftPath_extend : (h.liftPath hc x hx).extend = h.liftCurve hc x hx := by
  funext t
  rw [Path.extend, ContinuousMap.coe_mk, IccExtend_apply, liftPath_apply]
  show h.liftCurve hc x hx (max 0 (min 1 t)) = _
  rcases le_total t 0 with h0 | h0
  · rw [h.liftCurve_of_nonpos hc x hx h0,
      h.liftCurve_of_nonpos hc x hx (max_le le_rfl ((min_le_right _ _).trans h0))]
  rcases le_total 1 t with h1 | h1
  · rw [h.liftCurve_of_one_le hc x hx h1,
      h.liftCurve_of_one_le hc x hx (le_max_of_le_right (le_min le_rfl h1))]
  · rw [min_eq_right h1, max_eq_right h0]

theorem range_liftPath : range (h.liftPath hc x hx) = h.liftCurve hc x hx '' Icc 0 1 := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

omit hx in
/-- **Lifts of a ray meeting before the tip start at the same point.** -/
theorem eq_of_liftCurve_eq {x x' : X} (hx : F x = c₀) (hx' : F x' = c₀) {t : ℝ} (ht : t < 1)
    (he : h.liftCurve hc x hx t = h.liftCurve hc x' hx' t) : x = x' := by
  rw [h.liftCurve_of_lt hc x hx ht, h.liftCurve_of_lt hc x' hx' ht] at he
  have := h.eq_liftIio hc x' hx' ⟨t, ht⟩ he (h.comp_liftIio hc x hx)
  have h0 := congrArg (fun ℓ : C(Iio (1 : ℝ), X) => ℓ zeroIio) this
  rw [h.liftIio_zero, h.liftIio_zero] at h0
  exact h0

omit x hx in
/-- **Every point over the open ray lies on a lift.** -/
theorem exists_liftCurve_eq {q : X} {t : ℝ} (ht : t < 1) (hq : F q = starSeg c₀ c t) :
    ∃ (x : X) (hx : F x = c₀), h.liftCurve hc x hx t = q := by
  obtain ⟨ℓ, ⟨hℓt, hℓ⟩, -⟩ := h.existsUnique_lift hc ⟨t, ht⟩ (e₀ := q) hq
  have hx : F (ℓ zeroIio) = c₀ := by
    have := congrFun hℓ zeroIio
    simp only [comp_apply] at this
    rw [this]
    exact starSeg_zero c₀ c
  refine ⟨ℓ zeroIio, hx, ?_⟩
  have hl := h.eq_liftIio hc (ℓ zeroIio) hx zeroIio (by rw [h.liftIio_zero]) hℓ
  rw [h.liftCurve_of_lt hc _ hx ht, ← hl, hℓt]

omit x hx in
/-- **Every point over a tip is the endpoint of a lift.** -/
theorem exists_liftEnd_eq {q : X} (hq : F q = c) :
    ∃ (x : X) (hx : F x = c₀), h.liftEnd hc x hx = q := by
  by_contra hno
  push Not at hno
  set ι := {x : X // F x = c₀}
  have : Finite ι := (h.finite c₀).to_subtype
  set E : Set X := range (fun x : ι => h.liftEnd hc x.1 x.2)
  have hE : IsCompact E := (finite_range _).isCompact
  have hqE : q ∉ E := by
    rintro ⟨x, hx⟩
    exact hno x.1 x.2 hx
  obtain ⟨W, N, hWo, hNo, hqW, hEN, hWN⟩ := SeparatedNhds.of_isCompact_isCompact
    isCompact_singleton hE (disjoint_singleton_left.mpr hqE)
  have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ x : ι, h.liftCurve hc x.1 x.2 t ∈ N := by
    rw [eventually_all]
    intro x
    have hc1 := ((h.continuous_liftCurve hc x.1 x.2).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
    rw [h.liftCurve_of_one_le hc x.1 x.2 le_rfl] at hc1
    exact hc1.eventually (hNo.mem_nhds (hEN ⟨x, rfl⟩))
  have h2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), starSeg c₀ c t ∈ F '' W := by
    have hc1 := ((continuous_starSeg c₀ c).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rw [starSeg_one] at hc1
    exact hc1.eventually ((h.isOpenMap W hWo).mem_nhds ⟨q, hqW rfl, hq⟩)
  obtain ⟨t, ht1, ⟨q', hq'W, hq'⟩, ht⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  obtain ⟨x, hx, hxq⟩ := h.exists_liftCurve_eq hc (show t < 1 from ht) hq'
  exact disjoint_left.mp hWN hq'W (hxq ▸ ht1 ⟨x, hx⟩)

end StarSetup

end Lift

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.exists_tendsto_nhdsLT_of_proper
#print axioms PLaplaceGenus.GNIntegrate.StarSetup.isCoveringMapOn
#print axioms PLaplaceGenus.GNIntegrate.StarSetup.liftIio_of_nonpos
#print axioms PLaplaceGenus.GNIntegrate.StarSetup.continuous_liftCurve
#print axioms PLaplaceGenus.GNIntegrate.StarSetup.F_liftCurve
#print axioms PLaplaceGenus.GNIntegrate.StarSetup.liftPath_extend
#print axioms PLaplaceGenus.GNIntegrate.StarSetup.eq_of_liftCurve_eq
#print axioms PLaplaceGenus.GNIntegrate.StarSetup.exists_liftCurve_eq
#print axioms PLaplaceGenus.GNIntegrate.StarSetup.exists_liftEnd_eq
