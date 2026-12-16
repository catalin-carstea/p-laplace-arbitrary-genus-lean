import HolomorphicTraceGlobalRealization

/-!
# The critical set of a nonconstant holomorphic phase is null

* `volume_deriv_eq_zero_null` : for `g` holomorphic on a preconnected open `T ⊆ ℂ` which is not
  locally constant at any point of `T`, the critical set `{z ∈ T | g' z = 0}` is countable (its
  points are isolated, by the identity theorem for `g'`), hence Lebesgue-null.
* `not_eventually_eq_of_preconnected` : identity theorem on a preconnected open set of a Riemann
  surface (a holomorphic function taking two values there is nowhere locally constant).
* `isOscillatingPhase_of_source_subset` : such a function is an oscillating phase for every chart
  family with sources in that set.
* `exists_covers_source_subset` : finite chart covers with sources in a given open set, and
  `ConformalOpen.exists_chart_source_subset` : small isothermal charts.
-/

noncomputable section
open Set Filter Function Complex MeasureTheory
open scoped Topology Manifold ContDiff

namespace PLaplaceGenus

/-- **The critical set of a nowhere locally constant holomorphic function is null.** -/
theorem volume_deriv_eq_zero_null {T : Set ℂ} (hT : IsOpen T)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g T)
    (hnc : ∀ z ∈ T, ¬ ∀ᶠ w in 𝓝 z, g w = g z) :
    volume {z ∈ T | deriv g z = 0} = 0 := by
  -- every critical point is isolated
  have hiso : ∀ z ∈ {z ∈ T | deriv g z = 0}, ∀ᶠ w in 𝓝[≠] z, deriv g w ≠ 0 := by
    intro z hz
    by_contra hfr
    rw [Filter.not_eventually] at hfr
    simp only [ne_eq, not_not] at hfr
    obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hT z hz.1
    have hBo : IsOpen (Metric.ball z r) := Metric.isOpen_ball
    have hgB : DifferentiableOn ℂ g (Metric.ball z r) := hg.mono hB
    have ha : AnalyticOnNhd ℂ (deriv g) (Metric.ball z r) := (hgB.analyticOnNhd hBo).deriv
    have h0 := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball z r).isPreconnected (Metric.mem_ball_self hr) hfr
    apply hnc z hz.1
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    exact hBo.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected hgB h0 hw
      (Metric.mem_ball_self hr)
  -- hence the critical set is discrete, so countable
  have hdisc : DiscreteTopology {z ∈ T | deriv g z = 0} := by
    rw [discreteTopology_subtype_iff]
    intro z hz
    rw [inf_principal_eq_bot]
    filter_upwards [hiso z hz] with w hw hwS
    exact hw hwS.2
  have hcount : ({z ∈ T | deriv g z = 0} : Set ℂ).Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable hdisc
  exact hcount.measure_zero volume

section Riemann

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y]

/-- `MDifferentiableAt` gives holomorphy of the reading in an atlas chart. -/
theorem differentiableAt_comp_symm_of_mdifferentiableAt {e : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ atlas ℂ Y) {f : Y → ℂ} {y : Y} (hy : y ∈ e.source)
    (h : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y) : DifferentiableAt ℂ (f ∘ e.symm) (e y) := by
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (e.symm (e y)) := by
    rw [e.left_inv hy]
    exact h
  exact mdifferentiableAt_iff_differentiableAt.1
    (h1.comp _ (mdifferentiableAt_atlas_symm he (e.map_source hy)))

/-- **Identity theorem on a connected open set of a Riemann surface.** A function holomorphic
on a preconnected open `V₀` which takes two different values on `V₀` is not locally constant at
any point of `V₀`. -/
theorem not_eventually_eq_of_preconnected {V₀ : Set Y} (hV₀ : IsOpen V₀)
    (hV₀c : IsPreconnected V₀) {f : Y → ℂ}
    (hf : ∀ y ∈ V₀, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y)
    (hnc : ∃ y₁ ∈ V₀, ∃ y₂ ∈ V₀, f y₁ ≠ f y₂) :
    ∀ y ∈ V₀, ¬ ∀ᶠ y' in 𝓝 y, f y' = f y := by
  set L : Set Y := {y | ∀ᶠ y' in 𝓝 y, f y' = f y} with hLdef
  have hLo : IsOpen L := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    filter_upwards [eventually_eventually_nhds.2 hy, hy] with y' h1 h2
    filter_upwards [h1] with y'' h3
    rw [h3, h2]
  -- points of `V₀` not in `L` have a neighbourhood not meeting `L`
  have hcl : ∀ y ∈ V₀, y ∉ L → ∀ᶠ y' in 𝓝 y, y' ∉ L := by
    intro y hyV hyL
    by_contra hfr
    rw [Filter.not_eventually] at hfr
    simp only [not_not] at hfr
    set e := chartAt ℂ y
    have he : e ∈ atlas ℂ Y := chart_mem_atlas ℂ y
    have hys : y ∈ e.source := mem_chart_source ℂ y
    set g : ℂ → ℂ := f ∘ e.symm
    have hWo : IsOpen (e.target ∩ e.symm ⁻¹' V₀) := e.isOpen_inter_preimage_symm hV₀
    have hzW : e y ∈ e.target ∩ e.symm ⁻¹' V₀ :=
      ⟨e.map_source hys, by rw [mem_preimage, e.left_inv hys]; exact hyV⟩
    obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hWo (e y) hzW
    have hgd : DifferentiableOn ℂ g (Metric.ball (e y) r) := by
      intro w hw
      have hwW := hB hw
      have h1 := differentiableAt_comp_symm_of_mdifferentiableAt he (e.map_target hwW.1)
        (hf _ hwW.2)
      rw [e.right_inv hwW.1] at h1
      exact h1.differentiableWithinAt
    have hS : e.source ∩ e ⁻¹' Metric.ball (e y) r ∈ 𝓝 y :=
      inter_mem (e.open_source.mem_nhds hys)
        ((e.continuousAt hys).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
    obtain ⟨y', hy'L, hy's, hy'B⟩ := (hfr.and_eventually hS).exists
    -- `g` is locally constant near `e y'`
    have hgc : ∀ᶠ w in 𝓝 (e y'), g w = g (e y') := by
      have hc : ContinuousAt e.symm (e y') := e.continuousAt_symm (e.map_source hy's)
      have hy'L' : ∀ᶠ y'' in 𝓝 (e.symm (e y')), f y'' = f (e.symm (e y')) := by
        rw [e.left_inv hy's]; exact hy'L
      exact hc.preimage_mem_nhds hy'L'
    have hd0 : ∀ᶠ w in 𝓝 (e y'), deriv g w = 0 := by
      filter_upwards [eventually_eventually_nhds.2 hgc] with w hw
      have : g =ᶠ[𝓝 w] fun _ => g (e y') := hw
      rw [this.deriv_eq, deriv_const]
    have hB' : IsOpen (Metric.ball (e y) r) := Metric.isOpen_ball
    have ha : AnalyticOnNhd ℂ (deriv g) (Metric.ball (e y) r) := (hgd.analyticOnNhd hB').deriv
    have h0 := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (e y) r).isPreconnected hy'B
      ((hd0.filter_mono nhdsWithin_le_nhds).frequently)
    -- so `g` is constant on the ball, and `y ∈ L`
    apply hyL
    filter_upwards [hS] with y'' hy''
    have h1 := hB'.is_const_of_deriv_eq_zero (convex_ball (e y) r).isPreconnected hgd h0 hy''.2
      (Metric.mem_ball_self hr)
    simp only [g, Function.comp_apply, e.left_inv hy''.1, e.left_inv hys] at h1
    exact h1
  -- `L` is relatively clopen in `V₀`
  intro y₀ hy₀ hy₀L
  have hLV : V₀ ⊆ L := by
    have hv : IsOpen {y | ∀ᶠ y' in 𝓝 y, y' ∉ L} := isOpen_setOfPred_eventually_nhds
    rcases (isPreconnected_iff_subset_of_disjoint.1 hV₀c) L {y | ∀ᶠ y' in 𝓝 y, y' ∉ L} hLo hv
      (fun y hy => by
        by_cases hyL : y ∈ L
        · exact Or.inl hyL
        · exact Or.inr (hcl y hy hyL))
      (by
        ext y
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _ hyL hev
        exact hev.self_of_nhds hyL) with h | h
    · exact h
    · exact absurd hy₀L ((h hy₀).self_of_nhds)
  -- hence `f` is constant on `V₀`
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hnc
  have hconst : ∀ y ∈ V₀, f y = f y₀ := by
    set u : Set Y := {y | ∀ᶠ y' in 𝓝 y, f y' = f y₀}
    set v : Set Y := {y | ∀ᶠ y' in 𝓝 y, f y' ≠ f y₀}
    rcases (isPreconnected_iff_subset_of_disjoint.1 hV₀c) u v isOpen_setOfPred_eventually_nhds
      isOpen_setOfPred_eventually_nhds
      (fun y hy => by
        by_cases hfy : f y = f y₀
        · left
          filter_upwards [hLV hy] with y' hy'
          rw [hy', hfy]
        · right
          filter_upwards [hLV hy] with y' hy'
          rw [hy']
          exact hfy)
      (by
        ext y
        simp only [u, v, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _ h1 h2
        exact h2.self_of_nhds h1.self_of_nhds) with h | h
    · exact fun y hy => (h hy).self_of_nhds
    · exact absurd rfl ((h hy₀).self_of_nhds)
  exact hne ((hconst y₁ hy₁).trans (hconst y₂ hy₂).symm)

/-- **An oscillating phase from a function holomorphic and nowhere locally constant on an open
set containing all chart sources of the family.** -/
theorem isOscillatingPhase_of_source_subset {ι' : Type*} {F : HolChartFamily Y ι'} {X : Set Y}
    {V₀ : Set Y} (hsrc : ∀ j, (F.chart j).source ⊆ V₀) {f : Y → ℂ}
    (hf : ∀ y ∈ V₀, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y)
    (hloc : ∀ y ∈ V₀, ¬ ∀ᶠ y' in 𝓝 y, f y' = f y) : F.IsOscillatingPhase X f := by
  have hholo : ∀ j, DifferentiableOn ℂ (F.phaseChart f j) (F.chart j).target := by
    intro j w hw
    have hs := (F.chart j).map_target hw
    have h1 := differentiableAt_comp_symm_of_mdifferentiableAt (F.chart_mem_atlas j) hs
      (hf _ (hsrc j hs))
    rw [(F.chart j).right_inv hw] at h1
    exact h1.differentiableWithinAt
  refine ⟨hholo, fun j => measure_mono_null ?_ (volume_deriv_eq_zero_null
    (F.chart j).open_target (hholo j) ?_)⟩
  · intro z hz
    exact ⟨F.core_subset_target j hz.1.1, hz.2⟩
  · intro z hz hev
    have hs := (F.chart j).map_target hz
    apply hloc _ (hsrc j hs)
    have hc : ContinuousAt (F.chart j) ((F.chart j).symm z) := (F.chart j).continuousAt hs
    have hev' : ∀ᶠ w in 𝓝 ((F.chart j) ((F.chart j).symm z)),
        F.phaseChart f j w = F.phaseChart f j z := by
      rw [(F.chart j).right_inv hz]; exact hev
    filter_upwards [hc.preimage_mem_nhds hev', (F.chart j).open_source.mem_nhds hs]
      with y' hy' hy's
    have h1 : F.phaseChart f j (F.chart j y') = f y' := by
      show f ((F.chart j).symm (F.chart j y')) = f y'
      rw [(F.chart j).left_inv hy's]
    have h2 : F.phaseChart f j z = f ((F.chart j).symm z) := rfl
    rw [← h1, ← h2]
    exact hy'

omit [IsManifold 𝓘(ℂ, ℂ) 1 Y] in
/-- **A finite chart cover with sources in a given open set.** If every point of `V₀` lies in the
source of an atlas chart whose source is contained in `V₀`, every compact `X ⊆ V₀` is covered by
a finite holomorphic chart family all of whose sources lie in `V₀`. -/
theorem exists_covers_source_subset {V₀ : Set Y}
    (hsh : ∀ y ∈ V₀, ∃ e ∈ atlas ℂ Y, y ∈ e.source ∧ e.source ⊆ V₀)
    {X : Set Y} (hX : IsCompact X) (hXV : X ⊆ V₀) :
    ∃ (ι' : Type) (_ : Fintype ι') (F : HolChartFamily Y ι'), F.covers X ∧
      ∀ j, (F.chart j).source ⊆ V₀ := by
  classical
  choose e he hye hesub using hsh
  have hδ : ∀ y : V₀, ∃ δ > 0, Metric.closedBall (e y y.2 y) δ ⊆ (e y y.2).target := fun y =>
    Metric.nhds_basis_closedBall.mem_iff.1
      ((e y y.2).open_target.mem_nhds ((e y y.2).map_source (hye y y.2)))
  choose δ hδpos hδsub using hδ
  let G : HolChartFamily Y V₀ :=
    { chart := fun y => e y y.2
      chart_mem_atlas := fun y => he y y.2
      core := fun y => Metric.closedBall (e y y.2 y) (δ y)
      isCompact_core := fun y => isCompact_closedBall _ _
      core_subset_target := fun y => hδsub y }
  have hmem : ∀ y : V₀, (y : Y) ∈ G.coreSet y := by
    intro y
    refine ⟨e y y.2 y, ?_, (e y y.2).left_inv (hye y y.2)⟩
    exact interior_mono Metric.ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (hδpos y))
  obtain ⟨t, ht⟩ := hX.elim_finite_subcover (fun y : V₀ => G.coreSet y)
    (fun y => G.isOpen_coreSet y) (fun x hx => mem_iUnion.2 ⟨⟨x, hXV hx⟩, hmem ⟨x, hXV hx⟩⟩)
  let F : HolChartFamily Y (Fin t.card) :=
    { chart := fun i => G.chart (t.equivFin.symm i)
      chart_mem_atlas := fun i => G.chart_mem_atlas _
      core := fun i => G.core (t.equivFin.symm i)
      isCompact_core := fun i => G.isCompact_core _
      core_subset_target := fun i => G.core_subset_target _ }
  refine ⟨Fin t.card, inferInstance, F, ?_, fun i => hesub _ _⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  refine mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, ?_⟩
  show x ∈ G.coreSet (t.equivFin.symm (t.equivFin ⟨y, hy⟩))
  rw [Equiv.symm_apply_apply]
  exact hxy

end Riemann

namespace ConformalOpen

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- **Small isothermal charts.** Every neighbourhood of a point of the conformal open set contains
the source of an isothermal chart at that point (shrink the disc of an isothermal chart). -/
theorem exists_chart_source_subset (hA : OrientedSurfaceCover c) {U : TopologicalSpace.Opens M}
    (N : OpenConformalDensity c U) (y : ConformalOpen hA N) {W : Set (ConformalOpen hA N)}
    (hW : W ∈ 𝓝 y) :
    ∃ e ∈ atlas ℂ (ConformalOpen hA N), y ∈ e.source ∧ e.source ⊆ W := by
  set D := chartData hA N y
  have hyD : y.val ∈ D.chartSource := mem_chartData_source hA N y
  have hsrc : y.val ∈ (c D.idx).chart.source := (c D.idx).source_subset hyD.1.1
  set q₀ := (c D.idx).coordinates y.val
  set z₀ := chartComplexIso q₀
  have hz₀ : z₀ ∈ Metric.ball D.center D.radius := hyD.2
  -- the neighbourhood read in the chart of `M`
  have hW' : ConformalOpen.val '' W ∈ 𝓝 y.val :=
    (isOpenEmbedding_val (hA := hA) (N := N)).isOpenMap.image_mem_nhds hW
  have hcont := (c D.idx).chart.continuousAt_extend_symm (I := 𝓡∂ 2) hsrc
  have hleft : (c D.idx).chart.extend (𝓡∂ 2) y.val = q₀ := rfl
  rw [hleft] at hcont
  have hpre : ((c D.idx).chart.extend (𝓡∂ 2)).symm ⁻¹' (ConformalOpen.val '' W) ∈ 𝓝 q₀ := by
    apply hcont.preimage_mem_nhds
    rw [← hleft, (c D.idx).chart.extend_left_inv hsrc]
    exact hW'
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.mem_nhds_iff.1 hpre
  set ρ := min ρ₁ (D.radius - dist z₀ D.center)
  have hρ : 0 < ρ := lt_min hρ₁ (sub_pos.2 hz₀)
  have hsub : Metric.ball z₀ ρ ⊆ Metric.ball D.center D.radius :=
    Metric.ball_subset_ball' (by
      have := min_le_right ρ₁ (D.radius - dist z₀ D.center)
      linarith)
  let D' : IsothermalOpenChartData N :=
    { idx := D.idx
      center := z₀
      radius := ρ
      map := D.map
      contDiff_map := D.contDiff_map
      contDiff_symm := D.contDiff_symm
      contDiffOn_map := D.contDiffOn_map.mono hsub
      ball_subset := fun z hz => D.ball_subset z (hsub hz)
      isothermal := fun z hz => D.isothermal z (hsub hz) }
  have hne : Nonempty U := ⟨⟨y.val, y.val_mem⟩⟩
  refine ⟨isothermalChart hA N D' hne, ⟨D', hne, rfl⟩, ?_, ?_⟩
  · rw [isothermalChart_source]
    exact ⟨hyD.1, (Metric.mem_ball_self hρ : z₀ ∈ Metric.ball z₀ ρ)⟩
  · intro x hx
    rw [isothermalChart_source] at hx
    obtain ⟨hxs, hxb⟩ := hx
    have hxc : x.val ∈ (c D.idx).chart.source := (c D.idx).source_subset hxs.1
    have hq : (c D.idx).coordinates x.val ∈ Metric.ball q₀ ρ₁ := by
      have h1 : dist (chartComplexIso ((c D.idx).coordinates x.val)) z₀ < ρ := hxb
      rw [LinearIsometryEquiv.dist_map] at h1
      exact lt_of_lt_of_le h1 (min_le_left _ _)
    have h2 := hball hq
    rw [mem_preimage] at h2
    have h3 : ((c D.idx).chart.extend (𝓡∂ 2)).symm ((c D.idx).coordinates x.val) = x.val :=
      (c D.idx).chart.extend_left_inv hxc
    rw [h3] at h2
    obtain ⟨w, hw, hwx⟩ := h2
    rwa [val_injective hwx] at hw

end ConformalOpen

end PLaplaceGenus

#print axioms PLaplaceGenus.volume_deriv_eq_zero_null
#print axioms PLaplaceGenus.not_eventually_eq_of_preconnected
#print axioms PLaplaceGenus.isOscillatingPhase_of_source_subset
#print axioms PLaplaceGenus.exists_covers_source_subset
#print axioms PLaplaceGenus.ConformalOpen.exists_chart_source_subset
