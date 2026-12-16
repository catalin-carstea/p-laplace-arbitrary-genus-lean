import SurfaceC1BackgroundConductivity
import SurfaceMatchedQuadraticBackground
import SurfaceIntrinsicIsometryFromChartMetrics
import SurfaceTransportedReconstruction
import SurfaceIntrinsicMetric

noncomputable section

open Function Matrix MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by simp

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N] [Fintype ι]
    (e : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ N) (c : ι → RelativelyCompactSurfaceChart N)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) N)
    (hd : ∀ i, ((c i).pullbackChart e.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (horient' : ∀ i j, ∀ q ∈ (((c i).pullbackChart e.toHomeomorph).coordinateChange
      ((c j).pullbackChart e.toHomeomorph)).source,
      0 < (fderivWithin ℝ (((c i).pullbackChart e.toHomeomorph).coordinateChange
        ((c j).pullbackChart e.toHomeomorph)) (((c i).pullbackChart e.toHomeomorph).coordinateChange
        ((c j).pullbackChart e.toHomeomorph)).source q).det)

local notation "d" => (fun i => pullbackChart (c i) (Diffeomorph.toHomeomorph e))
local notation "a" => toSobolevChartFamily c hc horient
local notation "b" => toSobolevChartFamily d hd horient'
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_ne_top
local notation "W" => SobolevChartFamily.compatibleSubmodule (p := 2) b two_ne_top
local notation "X" => BoundaryTraceSpace (p := 2) c hc
local notation "Y" => BoundaryTraceSpace (p := 2) d hd
local notation "T" => surfaceBoundaryTraceL c hc horient one_lt_two two_ne_top
local notation "S" => surfaceBoundaryTraceL d hd horient' one_lt_two two_ne_top

variable [PreconnectedSpace M] [PreconnectedSpace N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "Wp" => SobolevChartFamily.compatibleSubmodule (p := p) b hpTop
local notation "Tp" => surfaceBoundaryTraceL c hc horient hp hpTop
local notation "Sp" => surfaceBoundaryTraceL d hd horient' hp hpTop

omit [CompactSpace M] [CompactSpace N] [PreconnectedSpace M] [PreconnectedSpace N] in
set_option maxHeartbeats 4800000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A physical boundary equality through the given diffeomorphism gives
the corresponding equality of the actual p-trace chart representatives. -/
theorem surface_backgroundTrace_matches_of_physicalBoundary
    (u : Vp) (u' : Wp) {F : N → ℝ} {F' : M → ℝ}
    (hF : Continuous F) (hF' : Continuous F')
    (hboundary : EqOn F' (F ∘ e) ((𝓡∂ 2).boundary M))
    (hvalue : ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F ∘ (c i).coordinates.symm)
    (hvalue' : ∀ i, (W1p.value (u'.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F' ∘ (d i).coordinates.symm) :
    ∀ i, (boundaryTraceCoordinatesL (p := p) d hd (Sp u') i : ℝ → ℝ)
      =ᵐ[volume.restrict (c i).innerBoundaryWindow]
        (boundaryTraceCoordinatesL (p := p) c hc (Tp u) i : ℝ → ℝ) := by
  intro i
  have h := surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient hp hpTop u hF hvalue i
  have h' := surfaceBoundaryTraceL_eq_boundary_value_of_continuous d hd horient' hp hpTop
    u' hF' hvalue' i
  have hμ : (volume : Measure ℝ).restrict (c i).innerBoundaryWindow ≤
      volume.restrict (d i).innerBoundaryWindow :=
    Measure.restrict_mono_set volume (by rw [pullbackChart_innerBoundaryWindow])
  filter_upwards [h, ae_mono hμ h', ae_restrict_mem (c i).isOpen_innerBoundaryWindow.measurableSet]
    with y hy hy' hyW
  have hyt : surfaceBoundaryModelPoint y ∈ (c i).chart.target :=
    (c i).closedBall_subset_target (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (half_le_self (c i).radius_pos.le)
        ((c i).mem_innerBoundaryWindow_iff.1 hyW)))
  have hB : (𝓡∂ 2).IsBoundaryPoint ((c i).chart.symm (surfaceBoundaryModelPoint y)) := by
    rw [surfaceBoundaryPoint_iff_chart_zero (hc i) ((c i).chart.map_target hyt),
      (c i).chart.right_inv hyt]
    exact surfaceBoundaryLine_normal y
  have hBn : e.symm ((c i).chart.symm (surfaceBoundaryModelPoint y)) ∈ (𝓡∂ 2).boundary M := by
    rw [← e.preimage_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)]
    change e (e.symm ((c i).chart.symm (surfaceBoundaryModelPoint y))) ∈ (𝓡∂ 2).boundary N
    rw [e.apply_symm_apply]
    exact hB
  exact hy'.trans ((hboundary hBn).trans (by simpa only [Function.comp_apply, e.apply_symm_apply] using hy.symm))

omit [PreconnectedSpace N] in
set_option maxHeartbeats 13500000 in
set_option synthInstance.maxHeartbeats 265000 in
set_option backward.isDefEq.respectTransparency false in
/-- Given actual pullback equality of the two unweighted linearized
conductivities, the same transported p-trace identifies the backgrounds
and forces pointwise pullback equality of the original intrinsic metrics. -/
theorem surface_matchedBackground_and_intrinsicMetric_of_linearizedPullback
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (gN : IntrinsicMetric N) (gM : IntrinsicMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) N univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : Vp) (u' : Wp)
    {F : N → ℝ} {F' : M → ℝ}
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F) (hF' : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F')
    (hnc : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F x ≠ 0)
    (hnc' : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F' x ≠ 0)
    (hvalue : ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F ∘ (c i).coordinates.symm)
    (hvalue' : ∀ i, (W1p.value (u'.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F' ∘ (d i).coordinates.symm)
    (htrace : ∀ i, (boundaryTraceCoordinatesL (p := p) d hd (Sp u') i : ℝ → ℝ)
      =ᵐ[volume.restrict (c i).innerBoundaryWindow]
        (boundaryTraceCoordinatesL (p := p) c hc (Tp u) i : ℝ → ℝ)) :
    let g := SurfaceMetricInCharts.ofIntrinsic c hc gN
    let g' := SurfaceMetricInCharts.ofIntrinsic d hd gM
    let ρ' := ρ.pullbackSurface e
    let hρ' : ρ'.IsSubordinate (fun i => (d i).source) := by
      simpa only [pullbackChart_source, Diffeomorph.coe_toHomeomorph] using ρ.pullbackSurface_isSubordinate e hρ
    let v := NoncriticalCovectors.ofC1Representative hc horient F hF hnc
    let v' := NoncriticalCovectors.ofC1Representative hd horient' F' hF' hnc'
    let hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
    let C := SurfaceConductivityDensity.linearized hc horient hpR g (fun _ => 1)
      continuous_const (fun _ => zero_lt_one) v
    let C' := SurfaceConductivityDensity.linearized hd horient' hpR g' (fun _ => 1)
      continuous_const (fun _ => zero_lt_one) v'
    (∀ i q, q ∈ (c i).domain → C'.coeff i q = C.coeff i q) →
    (let part := surfaceWeightedPartition c hc horient g (fun _ => 1) ρ hρ
      ∀ w : Vp, Tp w = 0 → (a).metricFluxIntegral part.metric part.weighted u.1 w.1 = 0) →
    (let part := surfaceWeightedPartition d hd horient' g' (fun _ => 1) ρ' hρ'
      ∀ w : Wp, Sp w = 0 → (b).metricFluxIntegral part.metric part.weighted u'.1 w.1 = 0) →
    F' = F ∘ e ∧
      (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F' x =
        (mfderiv (𝓡∂ 2) 𝓘(ℝ) F (e x)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) e x)) ∧
      PreservesIntrinsicMetric e.toHomeomorph gM gN := by
  intro g g' ρ' hρ' v v' hpR C C' hC hweak hweak'
  obtain ⟨z, hz, _⟩ := existsUnique_contMDiffOneAtlasSection c hc horient (p := 2) two_ne_top hF
  obtain ⟨z', hz', _⟩ := existsUnique_contMDiffOneAtlasSection d hd horient' (p := 2) two_ne_top hF'
  have hinner' := pullbackChart_innerSource_cover c e.toHomeomorph hinner
  have hw : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C ρ z.1 w.1 = 0 :=
    C1_background_weak_for_its_linearizedDensity hc horient hp hpTop hinner
      g (fun _ => 1) continuous_const (fun _ => zero_lt_one) ρ hρ hF hnc u z hvalue hz hweak
  have hw' : ∀ w : W, S w = 0 → surfaceDensityFlux hd horient' C' ρ' z'.1 w.1 = 0 :=
    C1_background_weak_for_its_linearizedDensity hd horient' hp hpTop hinner'
      g' (fun _ => 1) continuous_const (fun _ => zero_lt_one) ρ' hρ' hF' hnc' u' z' hvalue' hz' hweak'
  have htrace₂ (i : ι) : (boundaryTraceCoordinatesL (p := 2) d hd (S z') i : ℝ → ℝ)
      =ᵐ[volume.restrict (c i).innerBoundaryWindow]
        (boundaryTraceCoordinatesL (p := 2) c hc (T z) i : ℝ → ℝ) := by
    have h₀ := surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient hp hpTop
      u hF.continuous hvalue i
    have h₂ := surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient one_lt_two two_ne_top
      z hF.continuous hz i
    have h₀' := surfaceBoundaryTraceL_eq_boundary_value_of_continuous d hd horient' hp hpTop
      u' hF'.continuous hvalue' i
    have h₂' := surfaceBoundaryTraceL_eq_boundary_value_of_continuous d hd horient' one_lt_two two_ne_top
      z' hF'.continuous hz' i
    have hμ : (volume : Measure ℝ).restrict (c i).innerBoundaryWindow ≤
        volume.restrict (d i).innerBoundaryWindow :=
      Measure.restrict_mono_set volume (by rw [pullbackChart_innerBoundaryWindow])
    filter_upwards [h₀, h₂, ae_mono hμ h₀', ae_mono hμ h₂', htrace i]
      with y hy₀ hy₂ hy₀' hy₂' hyTrace
    exact hy₂'.trans (hy₀'.symm.trans (hyTrace.trans (hy₀.trans hy₂.symm)))
  have hscalar := surfaceDensity_pullback_continuousBackground_eq e c hc hd horient horient'
    hinner root hroot g' C C' hC ρ hρ z z' hF.continuous hF'.continuous hz hz' htrace₂ hw hw'
  have hpR₂ : p.toReal ≠ 2 := by
    intro h
    apply hp₂
    rw [← ENNReal.ofReal_toReal hpTop, h]
    norm_num
  have hgrad := gradient_contMDiffOneAtlasSection_ae c hc horient two_ne_top hF z hz
  have hgrad' := gradient_contMDiffOneAtlasSection_ae d hd horient' two_ne_top hF' z' hz'
  have hG := surfaceMetric_eq_on_transportedCharts e c hc hd horient horient'
    hinner root hroot hpR hpR₂ g g' v v' ρ hρ z z' hgrad hgrad' htrace₂ hC hw hw'
  refine ⟨hscalar, ?_, ?_⟩
  · intro x
    rw [hscalar]
    exact mfderiv_comp x (hF.contMDiffAt.mdifferentiableAt one_ne_zero)
      (e.mdifferentiable (by simp) x)
  · have hclosed (i : ι) : EqOn (g'.coeff i) (g.coeff i) (c i).coordinateClosure := by
      have hsub := (c i).domain_subset_coordinateClosure (hc i)
      have hclosures : (d i).coordinateClosure = (c i).coordinateClosure := by
        rw [(d i).coordinateClosure_eq_closure_domain (hd i),
          (c i).coordinateClosure_eq_closure_domain (hc i), pullbackChart_domain]
      exact (show EqOn (g'.coeff i) (g.coeff i) (c i).domain from hG i).of_subset_closure
        (hclosures ▸ g'.continuousOn i) (g.continuousOn i) hsub
        (by rw [(c i).coordinateClosure_eq_closure_domain (hc i)])
    have hcover : (⋃ i, (c i).source) = univ := by
      apply Subset.antisymm (subset_univ _)
      rw [← hinner]
      exact iUnion_mono fun i => (c i).innerSource_subset_source
    exact preservesIntrinsicMetric_of_transportedChartMetrics e c hd hcover gM gN hclosed

end PLaplaceGenus

#print axioms PLaplaceGenus.surface_matchedBackground_and_intrinsicMetric_of_linearizedPullback

#print axioms PLaplaceGenus.surface_backgroundTrace_matches_of_physicalBoundary
