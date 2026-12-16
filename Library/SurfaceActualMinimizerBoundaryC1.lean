import SurfaceActualBoundaryCoefficientCover
import SurfaceBoundaryRegularitySupplementWeak
import SurfaceBoundaryRegularityActualPatches
import SurfaceWeakPChartCoefficientRegularity
import SurfaceAllPConnectedInteriorCriticalIndices
import SurfaceMinimizerBoundaryCover

noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace TauCeti Bundle
open scoped ContDiff Manifold ENNReal Topology Matrix.Norms.Elementwise

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := ENNReal.ofReal p) a ENNReal.ofReal_ne_top
local notation "T" => surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same weak section in the prescribed smooth trace fiber of the
smooth intrinsic metric has global C¹ values, with exactly its original
weak values almost everywhere in each original chart. -/
theorem exists_surfaceC1_of_actual_weakSolution_smoothBoundary
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    {σ : M → ℝ} (hσ : ContMDiff HS 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {f : M → ℝ} (hf : ContMDiff HS 𝓘(ℝ, ℝ) ∞ f)
    (u z : V) (hu : T u = T z)
    (hz : ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      f ∘ (c i).coordinates.symm)
    (hweak : let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
      let part := surfaceWeightedPartition c hc ho g₀ σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0) :
    ∃ F : M → ℝ, ContMDiff HS 𝓘(ℝ, ℝ) 1 F ∧
      ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
        F ∘ (c i).coordinates.symm := by
  have houter : (⋃ i, (c i).source) = univ := by
    apply Subset.antisymm (subset_univ _)
    rw [← hcover]
    exact iUnion_mono fun i => (c i).innerSource_subset_source
  obtain ⟨s, d, k, O, A, hpatch, hdata⟩ :=
    exists_actual_boundaryCoefficientCover c hc houter g hσ hσpos p
  let C := Sum.elim c d
  have hC : ∀ i, (C i).chart ∈ atlas H M :=
    Sum.rec hc (fun j => (hdata j).1.symm ▸ hc (k j))
  have hCo := surface_supplement_orientation c d k (fun j => (hdata j).1) ho
  let gC := SurfaceMetricInCharts.ofIntrinsic C hC g.toContinuousRiemannianMetric
  have hCoverC : (⋃ i, (C i).innerSource) = univ := by
    apply Subset.antisymm (subset_univ _)
    rw [← hcover]
    exact iUnion_subset fun i => subset_iUnion (fun j => (C j).innerSource) (Sum.inl i)
  obtain ⟨v, ⟨hvu, hvt⟩, _⟩ :=
    exists_surfaceSection_supplementWithSmoothTrace C hC hCo
      (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top hcover hf u z hu hz
  obtain ⟨ρC, hρC, _, _, hvWeak⟩ := exists_supplementPartition_preservesWeak C hC hCo
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top hcover gC σ ρ hρ u v hvu hweak
  have hG (j : ι ⊕ ↥s) : ContDiffOn ℝ ∞ (gC.coeff j) (C j).domain :=
    (contDiffOn_intrinsicChartPlaneMetric_of_smooth g (C j) (hC j)).mono
      (((C j).domain_subset_coordinateClosure (hC j)).trans (C j).coordinateClosure_subset_extendedTarget)
  have hAint := fun j => contDiffOn_surface_weightedPChartMatrix (p := p) (n := 3)
    hC gC σ hσ hσpos (fun j => (hG j).of_le (by simp)) j
  obtain ⟨vM, vChart, hM, hM₃, hMv, hchart, _⟩ :=
    surfaceWeakPChart_exists_connected_interior_regular_and_critical_indices
      hC hCo hCoverC hp gC σ hσ.continuous hσpos ρC hρC v hvWeak hAint
  have hAd (j : s) :=
    (show ContDiff ℝ ∞ (A j) from (hdata j).2.2.2.1)
  obtain ⟨vFace, hFace⟩ := exists_surface_boundaryC1_reads_of_smoothDatum C hC hCo hp
    gC σ hσ.continuous hσpos ρC hρC v hvWeak hf Sum.inr (fun j => (hdata j).2.1)
    O A (fun j => (hdata j).2.2.1) (fun j => (hAd j).contDiffOn)
    (fun j => (hdata j).2.2.2.2.1) (fun j => (hdata j).2.2.2.2.2.1)
    (fun j => hAint (Sum.inr j)) (fun j => hvt (Sum.inr j))
  let B (j : s) := ball (chartToNormalPlane (d j).center.val) ((d j).radius / 4096)
  have hFacePos (j : s) (q : ChartPlane) (hq : q ∈ chartToNormalPlane ⁻¹' B j) :
      (A j q).PosDef := by
    apply (hdata j).2.2.2.2.1 q
    apply (hdata j).2.2.1
    have hqd : dist q (d j).center.val < (d j).radius / 4096 := by
      change dist (chartToNormalPlane q) (chartToNormalPlane (d j).center.val) < _ at hq
      exact chartToNormalPlane.dist_map q (d j).center.val ▸ hq
    exact le_of_lt (hqd.trans_le (by linarith [(d j).radius_pos]))
  obtain ⟨F, hF, hvalues⟩ := exists_surfaceC1_same_weakValues_of_cover C hC v.val
    hM hM₃ vChart (fun j => (hchart j).1) (fun j => (hchart j).2.1) hMv
    Sum.inr B (fun _ => isOpen_ball) vFace (fun j => (hFace j).1) (fun j => (hFace j).2)
    hp A (fun j => (hAd j).continuous.continuousOn) hFacePos hpatch
  exact ⟨F, hF, fun i => hvu i ▸ hvalues (Sum.inl i)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceC1_of_actual_weakSolution_smoothBoundary
