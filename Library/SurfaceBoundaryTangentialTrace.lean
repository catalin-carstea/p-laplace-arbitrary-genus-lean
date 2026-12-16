import SurfaceBoundaryNoncriticality
import SurfaceRectangleGlobalTrace
import SurfaceC1SingularAdmissible
import SurfaceReducedResponse
import Mathlib.MeasureTheory.Measure.OpenPos

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

section

variable {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {f : M → ℝ}

include hd in
private theorem contDiffOn_boundaryCoordinateValue (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f) :
    ContDiffOn ℝ 1 (f ∘ d.coordinates.symm) d.coordinates.target := by
  intro q hq
  have hsrc : d.coordinates.symm q ∈ d.coordinates.source := d.coordinates.map_target hq
  have hs : d.coordinates.symm q ∈ d.chart.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hsrc
  have h := (contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ)
    (IsManifold.subset_maximalAtlas hd) hs).1 (hf (d.coordinates.symm q)).contMDiffWithinAt
  rw [contMDiffWithinAt_iff_contDiffWithinAt] at h
  simp only [preimage_univ, univ_inter, coordinates, d.coordinates.right_inv hq] at h
  exact h.mono (d.chart.extend_target_subset_range (I := 𝓡∂ 2))

include hd in
set_option maxHeartbeats 3300000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The tangential component of the actual C¹ differential is the
ordinary derivative of the boundary value in the flat face coordinate. -/
theorem hasDerivAt_surfaceBoundaryValue (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f)
    {y : ℝ} (hy : y ∈ d.innerBoundaryWindow) :
    HasDerivAt (fun s => f (d.chart.symm (surfaceBoundaryModelPoint s)))
      (surfaceChartCovector f d (chartProductCoordinates.symm (0, y)) 1) y := by
  let I := 𝓡∂ 2
  let w := surfaceBoundaryModelPoint y
  let q := surfaceBoundaryLine y
  let B := f ∘ d.coordinates.symm
  have hw : w ∈ d.chart.target :=
    d.closedBall_subset_target (ball_subset_closedBall (ball_subset_ball (half_le_self d.radius_pos.le)
      (d.mem_innerBoundaryWindow_iff.1 hy)))
  have hq : q ∈ d.coordinates.target := by
    have h : d.coordinates.target = I.symm ⁻¹' d.chart.target ∩ range I := d.chart.extend_target
    rw [h]
    exact ⟨by change I.symm (I w) ∈ d.chart.target; rwa [I.left_inv], ⟨w, rfl⟩⟩
  have hfq : HasFDerivWithinAt B (fderivWithin ℝ B d.coordinates.target q) d.coordinates.target q :=
    (((contDiffOn_boundaryCoordinateValue d hd hf) q hq).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  let L := fderivWithin ℝ B d.coordinates.target q
  have hI := ((I.contMDiff (n := ∞) w).mdifferentiableAt (by decide)).hasMFDerivAt
  change HasMFDerivAt I (𝓘(ℝ, SurfacePlane)) I w (mfderiv I (𝓘(ℝ, SurfacePlane)) I w) at hI
  rw [mfderiv_surfaceModel] at hI
  have hmaps : MapsTo I d.chart.target d.coordinates.target := by
    intro z hz
    rw [show d.coordinates.target = I.symm ⁻¹' d.chart.target ∩ range I from d.chart.extend_target]
    exact ⟨by change I.symm (I z) ∈ d.chart.target; rwa [I.left_inv], ⟨z, rfl⟩⟩
  have hcomp := hfq.hasMFDerivWithinAt.comp w hI.hasMFDerivWithinAt hmaps
  have heq : B ∘ I = f ∘ d.chart.symm := by
    funext z
    change f (d.chart.symm (I.symm (I z))) = f (d.chart.symm z)
    rw [I.left_inv]
  have hman : mfderiv I 𝓘(ℝ, ℝ) (f ∘ d.chart.symm) w = L := by
    have h := (hcomp.hasMFDerivAt (d.chart.open_target.mem_nhds hw)).mfderiv
    rw [heq] at h
    change mfderiv I 𝓘(ℝ, ℝ) (f ∘ d.chart.symm) w = L.comp (ContinuousLinearMap.id ℝ SurfacePlane) at h
    rwa [ContinuousLinearMap.comp_id] at h
  have hdiff : MDifferentiableAt I I d.chart.symm w :=
    (mdifferentiable_of_mem_atlas (I := I) hd).symm.mdifferentiableAt hw
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (d.chart.symm w) := (hf _).mdifferentiableAt (by decide)
  have hchain := mfderiv_comp w hfd hdiff
  have hq' : chartProductCoordinates.symm (0, y) = q := by
    apply chartProductCoordinates.injective
    simp [q]
  have hL : L (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      surfaceChartCovector f d (chartProductCoordinates.symm (0, y)) 1 := by
    rw [hq', ← hman, hchain]
    change _ = (mfderiv I 𝓘(ℝ, ℝ) f (d.chart.symm (I.symm (I w)))).comp
      (intrinsicInverseChartDeriv d (I.symm (I w))) (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    rw [I.left_inv]
    rfl
  have hLine : HasDerivAt surfaceBoundaryLine (EuclideanSpace.basisFun (Fin 2) ℝ 1) y := by
    unfold surfaceBoundaryLine
    simp only [EuclideanSpace.basisFun_apply]
    simpa only [id_eq, one_smul] using
      (hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hmem : ∀ᶠ s in 𝓝 y, surfaceBoundaryLine s ∈ d.coordinates.target := by
    filter_upwards [d.isOpen_innerBoundaryWindow.mem_nhds hy] with s hs
    have h₀ := d.mem_innerBoundaryWindow_iff.1 hs
    have hs' : surfaceBoundaryModelPoint s ∈ d.chart.target := by
      apply d.closedBall_subset_target
      apply ball_subset_closedBall
      exact ball_subset_ball (half_le_self d.radius_pos.le) h₀
    exact hmaps hs'
  change HasFDerivWithinAt B L d.coordinates.target (surfaceBoundaryLine y) at hfq
  have heqLine : B ∘ surfaceBoundaryLine = (fun s => f (d.chart.symm (surfaceBoundaryModelPoint s))) := by
    funext s
    exact congrFun heq (surfaceBoundaryModelPoint s)
  have hdLine : HasDerivAt (B ∘ surfaceBoundaryLine) (L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) y :=
    hfq.comp_hasDerivAt y hLine hmem
  exact heqLine ▸ hL ▸ hdLine

end

section

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

include hc horient hp in
set_option maxHeartbeats 3900000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A common actual fractional trace gives the same tangential
differential all along a C¹ boundary coordinate window. -/
theorem surfaceBoundaryCovectors_tangent_eq_of_common_trace
    (u₀ u₁ : V) (hu : T u₀ = T u₁)
    (f₀ f₁ : M → ℝ) (hf₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f₀)
    (hf₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f₁)
    (hval₀ : ∀ i, W1p.value (u₀.val i) =ᵐ[(a).chartMeasure i] f₀ ∘ (c i).coordinates.symm)
    (hval₁ : ∀ i, W1p.value (u₁.val i) =ᵐ[(a).chartMeasure i] f₁ ∘ (c i).coordinates.symm)
    (j : ι) :
    ∀ y ∈ (c j).innerBoundaryWindow,
      surfaceChartCovector f₀ (c j) (chartProductCoordinates.symm (0, y)) 1 =
        surfaceChartCovector f₁ (c j) (chartProductCoordinates.symm (0, y)) 1 := by
  let W := (c j).innerBoundaryWindow
  let b := fun y => (c j).chart.symm (surfaceBoundaryModelPoint y)
  let b₀ := f₀ ∘ b
  let b₁ := f₁ ∘ b
  have hmap : MapsTo surfaceBoundaryModelPoint W (c j).chart.target := by
    intro y hy
    exact (c j).closedBall_subset_target (ball_subset_closedBall (ball_subset_ball
      (half_le_self (c j).radius_pos.le) ((c j).mem_innerBoundaryWindow_iff.1 hy)))
  have hbc : ContinuousOn b W :=
    (c j).chart.symm.continuousOn.comp continuous_surfaceBoundaryModelPoint.continuousOn hmap
  have h0 := surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient hp hpTop
    u₀ hf₀.continuous hval₀ j
  have h1 := surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient hp hpTop
    u₁ hf₁.continuous hval₁ j
  rw [hu] at h0
  have hae : b₀ =ᵐ[(volume : Measure ℝ).restrict W] b₁ := Filter.EventuallyEq.trans (Filter.EventuallyEq.symm h0) h1
  have he : EqOn b₀ b₁ W := Measure.eqOn_open_of_ae_eq hae (c j).isOpen_innerBoundaryWindow
    (hf₀.continuous.comp_continuousOn hbc) (hf₁.continuous.comp_continuousOn hbc)
  intro y hy
  have hd₀ := hasDerivAt_surfaceBoundaryValue (c j) (hc j) hf₀ hy
  have hd₁ := hasDerivAt_surfaceBoundaryValue (c j) (hc j) hf₁ hy
  have heq : b₀ =ᶠ[𝓝 y] b₁ :=
    Filter.Eventually.mono ((c j).isOpen_innerBoundaryWindow.mem_nhds hy) (fun x hx => he hx)
  exact hd₀.unique (hd₁.congr_of_eventuallyEq heq)

section

variable [CompactSpace M] [PreconnectedSpace M]

include hc horient hp in
set_option maxHeartbeats 5600000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- At the shared smooth base trace, the measured symmetric responses
transfer noncriticality along the boundary and give the nonvanishing
affine homotopy, with neither coordinate flux nor tangential equality
supplied as a premise. -/
theorem surfaceBoundaryNoncritical_homotopy_of_symmetricResponses
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσ₀P : ∀ x, 0 < σ₀ x) (hσ₁P : ∀ x, 0 < σ₁ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ : V) (hbase : T u₀ = T u₁)
    (hbaseSmooth : T u₀ ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp)
    (hweak₀ : let part := surfaceWeightedPartition c hc horient g₀ σ₀ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₀.val w.val = 0)
    (hweak₁ : let part := surfaceWeightedPartition c hc horient g₁ σ₁ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₁.val w.val = 0)
    (hS : let E₀ := surfaceReducedEnergy hp hpTop c hc horient g₀ σ₀ ρ hρ
      let E₁ := surfaceReducedEnergy hp hpTop c hc horient g₁ σ₁ ρ hρ
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp, ∃ Q : ℝ,
        Tendsto (symmetricSecondQuotient E₀ (T u₀) k) (𝓝[≠] 0) (𝓝 Q) ∧
        Tendsto (symmetricSecondQuotient E₁ (T u₀) k) (𝓝[≠] 0) (𝓝 Q))
    (f₀ f₁ : M → ℝ) (hf₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f₀)
    (hf₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f₁)
    (hval₀ : ∀ i, W1p.value (u₀.val i) =ᵐ[(a).chartMeasure i] f₀ ∘ (c i).coordinates.symm)
    (hval₁ : ∀ i, W1p.value (u₁.val i) =ᵐ[(a).chartMeasure i] f₁ ∘ (c i).coordinates.symm)
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (hface : r.face ⊆ (c j).innerBoundaryWindow)
    (hNC : ∀ y ∈ r.face, surfaceChartCovector f₀ (c j) (chartProductCoordinates.symm (0, y)) ≠ 0) :
    ∀ y ∈ r.face, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • surfaceChartCovector f₀ (c j) (chartProductCoordinates.symm (0, y)) +
        t • surfaceChartCovector f₁ (c j) (chartProductCoordinates.symm (0, y)) ≠ 0 := by
  let E₀ := surfaceReducedEnergy hp hpTop c hc horient g₀ σ₀ ρ hρ
  let E₁ := surfaceReducedEnergy hp hpTop c hc horient g₁ σ₁ ρ hρ
  let Λ := fderiv ℝ E₀ (T u₀)
  let part₀ := surfaceWeightedPartition c hc horient g₀ σ₀ ρ hρ
  let part₁ := surfaceWeightedPartition c hc horient g₁ σ₁ ρ hρ
  have hEq : Λ = fderiv ℝ E₁ (T u₁) := by
    rw [← hbase]
    exact surface_current_eq_of_symmetricSecondResponses hp hpTop c hc horient hinner root hroot
      g₀ g₁ σ₀ σ₁ hσ₀ hσ₀P hσ₁ hσ₁P ρ hρ (T u₀) hbaseSmooth hS
  have hΛ₀ (w : V) : Λ (T w) = (a).metricFluxIntegral part₀.metric part₀.weighted u₀.val w.val :=
    surfaceReducedEnergy_fderiv_eq_flux_of_weak hp hpTop c hc horient hinner root hroot
      g₀ σ₀ hσ₀ hσ₀P ρ hρ u₀ w hweak₀
  have hΛ₁ (w : V) : Λ (T w) = (a).metricFluxIntegral part₁.metric part₁.weighted u₁.val w.val := by
    rw [hEq]
    exact surfaceReducedEnergy_fderiv_eq_flux_of_weak hp hpTop c hc horient hinner root hroot
      g₁ σ₁ hσ₁ hσ₁P ρ hρ u₁ w hweak₁
  exact surfaceBoundaryNoncritical_homotopy_of_commonCurrent_on_rectangle hc horient hp hpTop
    g₀ g₁ σ₀ σ₁ hσ₀ hσ₁ hσ₀P hσ₁P ρ ρ hρ hρ u₀ u₁ Λ hΛ₀ hΛ₁ j r
    (surfaceChartCovector f₀ (c j)) (surfaceChartCovector f₁ (c j))
    (gradient_contMDiffOneAtlasSection_ae c hc horient hpTop hf₀ u₀ hval₀ j)
    (gradient_contMDiffOneAtlasSection_ae c hc horient hpTop hf₁ u₁ hval₁ j)
    (surfaceChartCovector_continuousOn_c1 f₀ hf₀ (c j) (hc j))
    (surfaceChartCovector_continuousOn_c1 f₁ hf₁ (c j) (hc j))
    (fun y hy => surfaceBoundaryCovectors_tangent_eq_of_common_trace hc horient hp hpTop
      u₀ u₁ hbase f₀ f₁ hf₀ hf₁ hval₀ hval₁ j y (hface hy)) hNC

end

end

end PLaplaceGenus

#print axioms PLaplaceGenus.hasDerivAt_surfaceBoundaryValue
#print axioms PLaplaceGenus.surfaceBoundaryCovectors_tangent_eq_of_common_trace
#print axioms PLaplaceGenus.surfaceBoundaryNoncritical_homotopy_of_symmetricResponses
