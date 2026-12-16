import SurfaceCommonLinearizedDN

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem one_lt_twoE : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem two_finite : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_finite
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop
local notation "T₂" => surfaceBoundaryTraceL c hc ho one_lt_twoE two_finite
local notation "X" => BoundaryTraceSpace (p := p) c hc
local notation "X₂" => BoundaryTraceSpace (p := 2) c hc

local notation "HS" => (𝓡∂ 2)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "E" => ChartPlane

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
/-- The noncritical actual first solution has a symmetric response in
every smooth trace direction. The quadratic trace lift uses the same
smooth representative as the original direction. -/
theorem exists_symmetricResponse_of_noncritical_actualTrace
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V) {F : M → ℝ} (hF : ContMDiff HS IR 1 F)
    (hnc : ∀ x, mfderiv HS IR F x ≠ 0)
    (hval : ∀ i, (W1p.value (u.1 i) : E → ℝ) =ᵐ[(a).chartMeasure i]
      F ∘ (c i).coordinates.symm)
    (hweak : let part := surfaceWeightedPartition c hc ho g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.1 w.1 = 0) :
    let energy := surfaceReducedEnergy hp hpTop c hc ho g σ ρ hρ
    ∀ k ∈ smoothSurfaceTraceSubmodule c hc ho hpTop hp, ∃ Q : ℝ,
      Tendsto (symmetricSecondQuotient energy (T u) k) (𝓝[≠] 0) (𝓝 Q) := by
  intro energy k hk
  obtain ⟨z, ⟨ψ,hψ,hz⟩, hTz⟩ :=
    (mem_smoothSurfaceTraceSubmodule c hc ho hpTop hp k).mp hk
  obtain ⟨z₂,hz₂,_⟩ := existsUnique_smoothAtlasSection c hc ho two_finite hψ
  let C := SurfaceConductivityDensity.linearized hc ho
    (show 1 < p.toReal from by simpa using ENNReal.toReal_strict_mono hpTop hp) g σ hσ hσpos
    (NoncriticalCovectors.ofC1Representative hc ho F hF hnc)
  obtain ⟨_,Λ,_,_,_,hQc,hmin⟩ :=
    exists_surfaceDensity_DN_quadraticMinimum hc ho C g hinner root hroot ρ hρ
  refine ⟨Λ (T₂ z₂) (T₂ z₂), ?_⟩
  rw [← hTz]
  exact surfaceLinearizedDN_diagonal_is_secondResponse hc ho hp hpTop
    hp₂ hinner root hroot g σ hσ hσpos ρ hρ u hF hnc hval hweak
    z z₂ ψ hz hz₂ Λ hQc (hmin (T₂ z₂))

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_symmetricResponse_of_noncritical_actualTrace
