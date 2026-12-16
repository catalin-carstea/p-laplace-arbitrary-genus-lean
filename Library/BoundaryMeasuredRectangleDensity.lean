import BoundaryMeasuredIntrinsicTrace
import SurfaceChartBoundaryFlux
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open Filter Function MeasureTheory Set Metric TauCeti
open scoped ContDiff Manifold ENNReal Topology NNReal

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)
private abbrev Plane := ℝ × ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι] [Nonempty (Bd M)]
    [MeasurableSpace (Bd M)] [BorelSpace (Bd M)]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "Test" => C^∞⟮𝓡 1, Bd M; 𝓘(ℝ), ℝ⟯
local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop

omit [CompactSpace M] [Nonempty (Bd M)] in
set_option maxHeartbeats 5300000 in
set_option synthInstance.maxHeartbeats 210000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transfer the actual rectangle current pairing to the given measured
boundary measure. The tested function is identified via the intrinsic
smooth trace map, so both pairings use the same weak functional. -/
theorem surfaceBoundaryCurrent_localMeasured_pairing
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσ₀ : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V) (Λ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ)
    (hΛ : let part := surfaceWeightedPartition c hc ho g σ ρ hρ
      ∀ z : V, Λ (T z) = (a).metricFluxIntegral part.metric part.weighted u.val z.val)
    (S : Test →ₗ[ℝ] BoundaryTraceSpace (p := p) c hc)
    (hS : ∀ (k : Test) (f : M → ℝ) (z : V), Continuous f →
      (∀ x : Bd M, f x.val = k x) →
      (∀ i, (W1p.value (z.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
        f ∘ (c i).coordinates.symm) → S k = T z)
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (v : ChartPlane → Covector)
    (hv : ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u.val j) q) = v q)
    (hJ : ContinuousOn (surfaceChartFluxVector p.toReal g σ j v) r.closedPositive)
    (μ : Measure (Bd M)) {U : Set (Bd M)} (hU : IsOpen U)
    (read : ℝ → Bd M) (ratio : ℝ → ℝ≥0) (hRatio : Measurable ratio)
    (hRead : AEMeasurable read (((volume : Measure ℝ).restrict r.face).withDensity
      (fun y => (ratio y : ℝ≥0∞))))
    (hArea : Measure.map read (((volume : Measure ℝ).restrict r.face).withDensity
      (fun y => (ratio y : ℝ≥0∞))) = μ.restrict U)
    (F : Bd M → ℝ) (hF : ContinuousOn F U)
    (hFread : ∀ y ∈ r.face, (ratio y : ℝ) * F (read y) =
      -(surfaceChartFluxVector p.toReal g σ j v (0,y)).1)
    (k : Test) (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ r.ambient)
    (hTrace : ∀ x : Bd M, surfaceRectangleTest (c := c) j φ x.val = k x)
    (hφread : ∀ y ∈ r.face, φ (0,y) = k (read y)) :
    Λ (S k) = ∫ x in U, k x * F x ∂μ := by
  let f := surfaceRectangleTest (c := c) j φ
  let ψ := φ ∘ chartProductCoordinates
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp chartProductCoordinates.contDiff
  have hψs : tsupport ψ ⊆ ball (c j).center.val (c j).radius := by
    intro q hq
    have hz : chartProductCoordinates q ∈ r.ambient := hφs
      (tsupport_comp_subset_preimage φ chartProductCoordinates.continuous hq)
    have h := r.inverse_maps_ambient hz
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  have hf : Continuous f := ((c j).smooth_subordinate_ambientCutoff (hc j) hψ hψs).1.continuous
  obtain ⟨z, hz, hGreen⟩ := exists_surfaceBoundaryCurrent_rectangle_pairing hc ho hp hpTop
    g σ hσ hσ₀ ρ hρ u Λ hΛ j r v hv hJ φ hφ hφs
  have hMeas : AEStronglyMeasurable (fun x => k x * F x)
      (Measure.map read (((volume : Measure ℝ).restrict r.face).withDensity
        (fun y => (ratio y : ℝ≥0∞)))) := by
    rw [hArea]
    exact ((ContMDiffMap.contMDiff k).continuous.continuousOn.mul hF).aestronglyMeasurable hU.measurableSet
  rw [hS k f z hf hTrace hz, hGreen, ← hArea, integral_map hRead hMeas,
    integral_withDensity_eq_integral_smul hRatio (fun y => k (read y) * F (read y)),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy
  change -(φ (0,y) * (surfaceChartFluxVector p.toReal g σ j v (0,y)).1) =
    (ratio y : ℝ) * (k (read y) * F (read y))
  rw [hφread y hy, ← mul_neg, mul_left_comm, hFread y hy]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceBoundaryCurrent_localMeasured_pairing
