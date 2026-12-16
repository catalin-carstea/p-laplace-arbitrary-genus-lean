import SurfaceAdmissibleCollar
import SurfaceBackgroundGradientBound
import SurfaceSubquadraticResponse

open Filter Matrix MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp₂ : p < 2)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hp₂.ne_top
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a ENNReal.ofNat_ne_top
local notation "Xp" => BoundaryTraceSpace (p := p) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient hp hp₂.ne_top
local notation "T₂" => surfaceBoundaryTraceL c hc horient (p := 2) (by norm_num) ENNReal.ofNat_ne_top

set_option maxHeartbeats 5700000 in
set_option synthInstance.maxHeartbeats 220000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth boundary datum supported in a noncritical inner chart patch
has the singular second variation prescribed by its quadratic trace fiber. -/
theorem exists_surfaceSubquadraticSecondVariation_boundaryPatch
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : Vp) (v : ι → ChartPlane → Covector)
    (hvc : ∀ i, ContinuousOn (v i) (c i).coordinateClosure)
    (hgrad : ∀ i, ∀ᵐ x ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.1 i) x) = v i x)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∀ w : Vp, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.1 w.1 = 0)
    (j : ι) {U : Set M} (hU : IsOpen U) (hUj : U ⊆ (c j).innerSource)
    (hnc : ∀ i x, x ∈ (c i).coordinateClosure → (c i).coordinates.symm x ∈ U → v i x ≠ 0)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hbU : MapsTo surfaceBoundaryModelPoint (tsupport b) ((c j).chart '' U)) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let bM := U.indicator fun x => b ((c j).chart x |>.val 1)
    let Q (z : V₂) (i : ι) (x : ChartPlane) := part.weighted i x *
      (WithLp.ofLp (W1p.gradient (z.1 i) x) ⬝ᵥ conductivity p.toReal (part.metric i x)
        (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ WithLp.ofLp (W1p.gradient (z.1 i) x))
    let E := surfaceReducedEnergy hp hp₂.ne_top c hc horient g σ ρ hρ
    ∃ (k : Xp) (z₀ : V₂) (q : ℝ),
      (∀ i, ∀ᵐ y ∂volume.restrict (c i).innerBoundaryWindow,
        (boundaryTraceCoordinatesL (p := p) c hc k i : ℝ → ℝ) y =
          bM ((c i).chart.symm (surfaceBoundaryModelPoint y))) ∧
      (∀ i, ∀ᵐ y ∂volume.restrict (c i).innerBoundaryWindow,
        (boundaryTraceCoordinatesL (p := 2) c hc (T₂ z₀) i : ℝ → ℝ) y =
          bM ((c i).chart.symm (surfaceBoundaryModelPoint y))) ∧
      let A : Set V₂ := {z | T₂ z = T₂ z₀ ∧
        (∀ i, ∀ᵐ x ∂(a).chartMeasure i,
          W1p.gradient (u.1 i) x = 0 → W1p.gradient (z.1 i) x = 0) ∧
        ∀ i, Integrable (Q z i) ((a).chartMeasure i)}
      IsGLB ((fun z => ∑ i, ∫ x, Q z i x ∂(a).chartMeasure i) '' A) q ∧
      Tendsto (traceBregmanQuotient E (fderiv ℝ E (T u)).toLinearMap (T u) k) (𝓝[≠] 0) (𝓝 q) ∧
      Tendsto (symmetricSecondQuotient E (T u) k) (𝓝[≠] 0) (𝓝 q) := by
  intro part bM Q E
  let : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
    fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
  let J := (a).compatibleExponent (p := p) (q := 2) hp₂.ne_top ENNReal.ofNat_ne_top hp₂.le
  obtain ⟨R, hR, hbound⟩ := exists_bound_chartMetricGradient hc horient hp₂.ne_top g v hvc u hgrad
  obtain ⟨f, z₀, hf, hfU, hfb, hzval, hzT, hz0, hzInt⟩ :=
    exists_surface_admissible_collar_lift c hc horient hp₂.ne_top j hU hUj hb hbc hbU
      v (fun i => (hvc i).mono inter_subset_left) hnc u
      (fun i => (hgrad i).mono fun _ hx _ => hx) g σ hσ ρ hρ
  obtain ⟨q, hglb, hlim, hsym⟩ := exists_surfaceSubquadraticSecondVariation hc horient hp hp₂
    hinner root hroot g σ hσ hσpos ρ hρ u hR hbound hweak z₀ ⟨rfl, hz0, hzInt⟩
  have hzval' (i : ι) : W1p.value ((J z₀).1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      f ∘ (c i).coordinates.symm :=
    ((a).compatibleExponent_value hp₂.ne_top ENNReal.ofNat_ne_top hp₂.le z₀ i).trans (hzval i)
  have hkT := surfaceBoundaryTraceL_eq_boundaryPatchDatum c hc horient hp hp₂.ne_top j hUj
    hf.continuous hfU hfb (J z₀) hzval'
  exact ⟨T (J z₀), z₀, q, hkT, hzT, hglb, hlim, hsym⟩

set_option maxHeartbeats 5700000 in
set_option synthInstance.maxHeartbeats 220000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth surface function whose boundary restriction is supported in a
compact subset of the noncritical open set gives the same admissible quadratic
trace problem, even when that support meets several boundary charts. -/
theorem exists_surfaceSubquadraticSecondVariation_smoothBoundarySupport
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : Vp) (v : ι → ChartPlane → Covector)
    (hvc : ∀ i, ContinuousOn (v i) (c i).coordinateClosure)
    (hgrad : ∀ i, ∀ᵐ x ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.1 i) x) = v i x)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∀ w : Vp, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.1 w.1 = 0)
    {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hnc : ∀ i x, x ∈ (c i).coordinateClosure → (c i).coordinates.symm x ∈ U → v i x ≠ 0)
    (f : M → ℝ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (houtside : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → x ∉ K → f x = 0) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let Q (z : V₂) (i : ι) (x : ChartPlane) := part.weighted i x *
      (WithLp.ofLp (W1p.gradient (z.1 i) x) ⬝ᵥ conductivity p.toReal (part.metric i x)
        (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ WithLp.ofLp (W1p.gradient (z.1 i) x))
    let E := surfaceReducedEnergy hp hp₂.ne_top c hc horient g σ ρ hρ
    ∃ (k : Xp) (z₀ : V₂) (q : ℝ),
      (∀ i, ∀ᵐ y ∂volume.restrict (c i).innerBoundaryWindow,
        (boundaryTraceCoordinatesL (p := p) c hc k i : ℝ → ℝ) y =
          f ((c i).chart.symm (surfaceBoundaryModelPoint y))) ∧
      (∀ i, ∀ᵐ y ∂volume.restrict (c i).innerBoundaryWindow,
        (boundaryTraceCoordinatesL (p := 2) c hc (T₂ z₀) i : ℝ → ℝ) y =
          f ((c i).chart.symm (surfaceBoundaryModelPoint y))) ∧
      let A : Set V₂ := {z | T₂ z = T₂ z₀ ∧
        (∀ i, ∀ᵐ x ∂(a).chartMeasure i,
          W1p.gradient (u.1 i) x = 0 → W1p.gradient (z.1 i) x = 0) ∧
        ∀ i, Integrable (Q z i) ((a).chartMeasure i)}
      IsGLB ((fun z => ∑ i, ∫ x, Q z i x ∂(a).chartMeasure i) '' A) q ∧
      Tendsto (traceBregmanQuotient E (fderiv ℝ E (T u)).toLinearMap (T u) k) (𝓝[≠] 0) (𝓝 q) ∧
      Tendsto (symmetricSecondQuotient E (T u) k) (𝓝[≠] 0) (𝓝 q) := by
  intro part Q E
  let : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
    fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
  let J := (a).compatibleExponent (p := p) (q := 2) hp₂.ne_top ENNReal.ofNat_ne_top hp₂.le
  obtain ⟨O, hOo, hKO, hOU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.2 hKU)
  obtain ⟨χ, hχ, _, hχsupp, hχK⟩ := exists_contMDiff_support_eq_eq_one_iff (I := 𝓡∂ 2)
    (n := ⊤) hOo hK.isClosed hKO
  let f₀ (x : M) := χ x * f x
  have hf₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f₀ := hχ.mul hf
  have hf₀U : tsupport f₀ ⊆ U := by
    exact tsupport_mul_subset_left.trans ((closure_mono (hχsupp.subset)).trans hOU)
  have hfb (x : M) (hx : (𝓡∂ 2).IsBoundaryPoint x) : f₀ x = f x := by
    change χ x * f x = f x
    by_cases hxK : x ∈ K
    · rw [(hχK x).mp hxK, one_mul]
    · rw [houtside x hx hxK, mul_zero]
  have hwindow (i : ι) (y : ℝ) (hy : y ∈ (c i).innerBoundaryWindow) :
      (𝓡∂ 2).IsBoundaryPoint ((c i).chart.symm (surfaceBoundaryModelPoint y)) := by
    have hyt : surfaceBoundaryModelPoint y ∈ (c i).chart.target :=
      (c i).closedBall_subset_target (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (half_le_self (c i).radius_pos.le)
          ((c i).mem_innerBoundaryWindow_iff.1 hy)))
    rw [surfaceBoundaryPoint_iff_chart_zero (hc i) ((c i).chart.map_target hyt),
      (c i).chart.right_inv hyt]
    exact surfaceBoundaryLine_normal y
  obtain ⟨z₀, hzval, _⟩ := existsUnique_smoothAtlasSection c hc horient (p := 2) ENNReal.ofNat_ne_top hf₀
  obtain ⟨hz0, hzInt⟩ := smoothAtlasSection_subquadratic_admissible_of_support c hc horient hp₂.ne_top
    hf₀ hf₀U v (fun i => (hvc i).mono inter_subset_left) hnc u (fun i => (hgrad i).mono fun _ hx _ => hx)
    z₀ hzval g σ hσ ρ hρ
  obtain ⟨R, hR, hbound⟩ := exists_bound_chartMetricGradient hc horient hp₂.ne_top g v hvc u hgrad
  obtain ⟨q, hglb, hlim, hsym⟩ := exists_surfaceSubquadraticSecondVariation hc horient hp hp₂
    hinner root hroot g σ hσ hσpos ρ hρ u hR hbound hweak z₀ ⟨rfl, hz0, hzInt⟩
  have hzval' (i : ι) : W1p.value ((J z₀).1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      f₀ ∘ (c i).coordinates.symm :=
    ((a).compatibleExponent_value hp₂.ne_top ENNReal.ofNat_ne_top hp₂.le z₀ i).trans (hzval i)
  refine ⟨T (J z₀), z₀, q, ?_, ?_, hglb, hlim, hsym⟩
  · intro i
    filter_upwards [surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient hp hp₂.ne_top
      (J z₀) hf₀.continuous hzval' i, ae_restrict_mem (c i).isOpen_innerBoundaryWindow.measurableSet] with y hy hyw
    exact hy.trans (hfb _ (hwindow i y hyw))
  · intro i
    filter_upwards [surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient
      (p := 2) (by norm_num) ENNReal.ofNat_ne_top z₀ hf₀.continuous hzval i,
      ae_restrict_mem (c i).isOpen_innerBoundaryWindow.measurableSet] with y hy hyw
    exact hy.trans (hfb _ (hwindow i y hyw))

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceSubquadraticSecondVariation_boundaryPatch
#print axioms PLaplaceGenus.exists_surfaceSubquadraticSecondVariation_smoothBoundarySupport
