import Proof.Glue.SurfaceCommonTraceNoncritical
import Proof.Glue.SurfaceNoncriticalSmoothDirectionResponse
import SurfaceActualMinimizerBoundaryC1

noncomputable section

open Bundle Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology Matrix.Norms.Elementwise

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  [PreconnectedSpace M] [Fintype ι] [ChartedSpace H M] [IsManifold HS ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas H M)
  (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]

local instance : IsManifold 𝓘(ℝ, E₁) ∞ ((HS).boundary M) := isManifold_boundary M

local notation "P" => ENNReal.ofReal p
local notation "hP" => (ENNReal.one_lt_ofReal.mpr hp)
local notation "hTop" => ENNReal.ofReal_ne_top
local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := P) a hTop
local notation "T" => surfaceBoundaryTraceL c hc ho hP hTop

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem one_lt_twoE : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem two_finite : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top

local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_finite
local notation "T₂" => surfaceBoundaryTraceL c hc ho one_lt_twoE two_finite
local notation "X" => BoundaryTraceSpace (p := P) c hc
local notation "X₂" => BoundaryTraceSpace (p := 2) c hc

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Equality of the actual nonlinear current or equality of the
existing smooth symmetric responses produces the second noncritical
actual background and one common quadratic DN map. -/
theorem exists_commonLinearizedDN_noncriticalSecond_of_equalData
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (o : Manifold.Orientation HS M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((HS).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hκo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation κ x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (κ ∘ (c j).coordinates.symm) q).det)
    (g₀ g₁ : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (σ₀ σ₁ : M → ℝ) (hσ₀ : ContMDiff HS IR ∞ σ₀) (hσ₁ : ContMDiff HS IR ∞ σ₁)
    (hσ₀P : ∀ x, 0 < σ₀ x) (hσ₁P : ∀ x, 0 < σ₁ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ z : V) (hbase : T u₀ = T u₁) (hzbase : T u₀ = T z)
    {f : M → ℝ} (hf : ContMDiff HS IR ∞ f)
    (hz : ∀ i, (W1p.value (z.1 i) : E → ℝ) =ᵐ[(a).chartMeasure i]
      f ∘ (c i).coordinates.symm)
    (hweak₀ : let m := SurfaceMetricInCharts.ofIntrinsic c hc g₀.toContinuousRiemannianMetric
      let part := surfaceWeightedPartition c hc ho m σ₀ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₀.val w.val = 0)
    (hweak₁ : let m := SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric
      let part := surfaceWeightedPartition c hc ho m σ₁ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₁.val w.val = 0)
    (F₀ : M → ℝ) (hF₀ : ContMDiff HS IR 1 F₀)
    (hval₀ : ∀ i, (W1p.value (u₀.1 i) : E → ℝ) =ᵐ[(a).chartMeasure i]
      F₀ ∘ (c i).coordinates.symm)
    (hNC : ∀ x, mfderiv HS IR F₀ x ≠ 0)
    (hBoundary : ((HS).boundary M).Nonempty) :
    let m₀ := SurfaceMetricInCharts.ofIntrinsic c hc g₀.toContinuousRiemannianMetric
    let m₁ := SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric
    let energy₀ := surfaceReducedEnergy hP hTop c hc ho m₀ σ₀ ρ hρ
    let energy₁ := surfaceReducedEnergy hP hTop c hc ho m₁ σ₁ ρ hρ
    ((∀ k : X, fderiv ℝ energy₀ k = fderiv ℝ energy₁ k) ∨
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc ho hTop hP, ∃ Q : ℝ,
        Tendsto (symmetricSecondQuotient energy₀ (T u₀) k) (𝓝[≠] 0) (𝓝 Q) ∧
        Tendsto (symmetricSecondQuotient energy₁ (T u₀) k) (𝓝[≠] 0) (𝓝 Q)) →
    ∃ (F₁ : M → ℝ) (hF₁ : ContMDiff HS IR 1 F₁)
      (hnc₁ : ∀ x, mfderiv HS IR F₁ x ≠ 0),
      (∀ i, (W1p.value (u₁.1 i) : E → ℝ) =ᵐ[(a).chartMeasure i]
        F₁ ∘ (c i).coordinates.symm) ∧
      let hpR : 1 < (P).toReal := by simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hp.le)] using hp
      let C₀ := SurfaceConductivityDensity.linearized hc ho hpR m₀ σ₀ hσ₀.continuous hσ₀P
        (NoncriticalCovectors.ofC1Representative hc ho F₀ hF₀ hNC)
      let C₁ := SurfaceConductivityDensity.linearized hc ho hpR m₁ σ₁ hσ₁.continuous hσ₁P
        (NoncriticalCovectors.ofC1Representative hc ho F₁ hF₁ hnc₁)
      ∃ (H₀ H₁ : X₂ →L[ℝ] V₂) (Λ : X₂ →L[ℝ] X₂ →L[ℝ] ℝ),
        (∀ k, T₂ (H₀ k) = k ∧ T₂ (H₁ k) = k) ∧
        (∀ k w, Λ k (T₂ w) = surfaceDensityFlux hc ho C₀ ρ (H₀ k).1 w.1) ∧
        (∀ k w, Λ k (T₂ w) = surfaceDensityFlux hc ho C₁ ρ (H₁ k).1 w.1) ∧
        ∀ k l, Λ k l = Λ l k := by
  intro m₀ m₁ energy₀ energy₁ hdata
  have hp₂E : P ≠ (2 : ℝ≥0∞) := by
    intro h
    apply hp₂
    simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hp.le), ENNReal.toReal_ofNat]
      using congrArg ENNReal.toReal h
  have hbaseSmooth : T u₀ ∈ smoothSurfaceTraceSubmodule c hc ho hTop hP :=
    (mem_smoothSurfaceTraceSubmodule c hc ho hTop hP _).mpr ⟨z,⟨f,hf,hz⟩,hzbase.symm⟩
  have hS : ∀ k ∈ smoothSurfaceTraceSubmodule c hc ho hTop hP, ∃ Q : ℝ,
      Tendsto (symmetricSecondQuotient energy₀ (T u₀) k) (𝓝[≠] 0) (𝓝 Q) ∧
      Tendsto (symmetricSecondQuotient energy₁ (T u₀) k) (𝓝[≠] 0) (𝓝 Q) := by
    rcases hdata with hcur | hs
    · have hE : energy₀ = energy₁ :=
        surfaceReducedEnergy_eq_of_currentDiagonal hc ho hP hTop
          hinner root hroot m₀ m₁ σ₀ σ₁ hσ₀.continuous hσ₁.continuous hσ₀P hσ₁P ρ hρ
          (fun k => DFunLike.congr_fun (hcur k) k)
      intro k hk
      obtain ⟨Q,hQ⟩ := exists_symmetricResponse_of_noncritical_actualTrace hc ho hP hTop hp₂E
        hinner root hroot m₀ σ₀ hσ₀.continuous hσ₀P ρ hρ u₀ hF₀ hNC hval₀ hweak₀ k hk
      exact ⟨Q,hQ,hE ▸ hQ⟩
    · exact hs
  obtain ⟨F₁,hF₁,hval₁⟩ := exists_surfaceC1_of_actual_weakSolution_smoothBoundary c hc ho hp
    hinner g₁ hσ₁ hσ₁P ρ hρ hf u₁ z (hbase.symm.trans hzbase) hz hweak₁
  have hA (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _)) (σ : M → ℝ)
      (hσ : ContMDiff HS IR ∞ σ) (hσP : ∀ x, 0 < σ x) :
      ∀ j, ContDiffOn ℝ 3 (fun q => weightedPChartMatrix p (σ ((c j).coordinates.symm q))
        ((SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric).coeff j q))
        (c j).domain := by
    apply contDiffOn_surface_weightedPChartMatrix hc _ σ hσ hσP
    intro j
    exact (((contDiffOn_intrinsicChartPlaneMetric_of_smooth g (c j) (hc j)).mono
      (((c j).domain_subset_coordinateClosure (hc j)).trans
        (c j).coordinateClosure_subset_extendedTarget))).of_le (by simp)
  have hnc₁ := surfaceCommonTrace_noncriticalSecond_of_actualC1 hc ho hp
    hinner root hroot o lb hlb κ hκ hκo hRef m₀ m₁ σ₀ σ₁
    hσ₀.continuous hσ₁.continuous hσ₀P hσ₁P ρ hρ u₀ u₁ hbase hbaseSmooth
    hweak₀ hweak₁ hS (hA g₀ σ₀ hσ₀ hσ₀P) (hA g₁ σ₁ hσ₁ hσ₁P)
    F₀ F₁ hF₀ hF₁ hval₀ hval₁ hNC hBoundary
  refine ⟨F₁,hF₁,hnc₁,hval₁,?_⟩
  apply exists_commonLinearizedDN_of_equalData hc ho hP hTop hp₂E
    hinner root hroot m₀ m₁ σ₀ σ₁ hσ₀.continuous hσ₁.continuous hσ₀P hσ₁P ρ hρ u₀ u₁ hbase
    hF₀ hF₁ hNC hnc₁ hval₀ hval₁ hweak₀ hweak₁
  right
  intro k hk r₀ r₁ h₀ h₁
  obtain ⟨Q,hQ₀,hQ₁⟩ := hS k hk
  rw [hbase] at hQ₁
  exact (tendsto_nhds_unique h₀ hQ₀).trans (tendsto_nhds_unique hQ₁ h₁)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_commonLinearizedDN_noncriticalSecond_of_equalData
