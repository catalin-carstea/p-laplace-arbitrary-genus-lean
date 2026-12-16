import Proof.Glue.SurfaceCommonTraceNoncriticalLinearizedDN
import SurfaceReducedResponse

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

local instance commonSeedBoundaryManifold : IsManifold 𝓘(ℝ, E₁) ∞ ((HS).boundary M) := isManifold_boundary M

local notation "P" => ENNReal.ofReal p
local notation "hP" => (ENNReal.one_lt_ofReal.mpr hp)
local notation "hTop" => ENNReal.ofReal_ne_top
local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := P) a hTop
local notation "T" => surfaceBoundaryTraceL c hc ho hP hTop

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance commonSeedQuadraticTraceFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem commonSeedOneLtTwoE : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem commonSeedTwoFinite : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top

local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a commonSeedTwoFinite
local notation "T₂" => surfaceBoundaryTraceL c hc ho commonSeedOneLtTwoE commonSeedTwoFinite
local notation "X" => BoundaryTraceSpace (p := P) c hc
local notation "X₂" => BoundaryTraceSpace (p := 2) c hc

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual smooth noncritical solution supplies its own trace lift.
Select the second weak solution in that fiber, then obtain the common
linearized DN map and the noncritical read of the same second solution. -/
theorem exists_commonLinearizedDN_of_smoothNoncriticalSeed
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (o : Manifold.Orientation HS M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((HS).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hκo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation κ x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (κ ∘ (c j).coordinates.symm) q).det)
    (g₀ g₁ : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (weight₀ weight₁ : M → ℝ) (hweight₀ : ContMDiff HS IR ∞ weight₀) (hweight₁ : ContMDiff HS IR ∞ weight₁)
    (hweight₀Pos : ∀ x, 0 < weight₀ x) (hweight₁Pos : ∀ x, 0 < weight₁ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₀ : V)
    (hweak₀ : let m := SurfaceMetricInCharts.ofIntrinsic c hc g₀.toContinuousRiemannianMetric
      let part := surfaceWeightedPartition c hc ho m weight₀ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₀.val w.val = 0)
    (F₀ : M → ℝ) (hF₀ : ContMDiff HS IR ∞ F₀)
    (hval₀ : ∀ i, (W1p.value (u₀.1 i) : E → ℝ) =ᵐ[(a).chartMeasure i]
      F₀ ∘ (c i).coordinates.symm)
    (hNC : ∀ x, mfderiv HS IR F₀ x ≠ 0)
    (hBoundary : ((HS).boundary M).Nonempty) :
    let m₀ := SurfaceMetricInCharts.ofIntrinsic c hc g₀.toContinuousRiemannianMetric
    let m₁ := SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric
    let energy₀ := surfaceReducedEnergy hP hTop c hc ho m₀ weight₀ ρ hρ
    let energy₁ := surfaceReducedEnergy hP hTop c hc ho m₁ weight₁ ρ hρ
    ((∀ k : X, fderiv ℝ energy₀ k = fderiv ℝ energy₁ k) ∨
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc ho hTop hP, ∃ Q : ℝ,
        Tendsto (symmetricSecondQuotient energy₀ (T u₀) k) (𝓝[≠] 0) (𝓝 Q) ∧
        Tendsto (symmetricSecondQuotient energy₁ (T u₀) k) (𝓝[≠] 0) (𝓝 Q)) →
    ∃ u₁ : V, T u₀ = T u₁ ∧
      (let part := surfaceWeightedPartition c hc ho m₁ weight₁ ρ hρ
       ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₁.val w.val = 0) ∧
      ∃ (F₁ : M → ℝ) (hF₁ : ContMDiff HS IR 1 F₁)
      (hnc₁ : ∀ x, mfderiv HS IR F₁ x ≠ 0),
      (∀ i, (W1p.value (u₁.1 i) : E → ℝ) =ᵐ[(a).chartMeasure i]
        F₁ ∘ (c i).coordinates.symm) ∧
      let hpR : 1 < (P).toReal := by simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hp.le)] using hp
      let C₀ := SurfaceConductivityDensity.linearized hc ho hpR m₀ weight₀ hweight₀.continuous hweight₀Pos
        (NoncriticalCovectors.ofC1Representative hc ho F₀ (hF₀.of_le (by simp)) hNC)
      let C₁ := SurfaceConductivityDensity.linearized hc ho hpR m₁ weight₁ hweight₁.continuous hweight₁Pos
        (NoncriticalCovectors.ofC1Representative hc ho F₁ hF₁ hnc₁)
      ∃ (H₀ H₁ : X₂ →L[ℝ] V₂) (Λ : X₂ →L[ℝ] X₂ →L[ℝ] ℝ),
        (∀ k, T₂ (H₀ k) = k ∧ T₂ (H₁ k) = k) ∧
        (∀ k w, Λ k (T₂ w) = surfaceDensityFlux hc ho C₀ ρ (H₀ k).1 w.1) ∧
        (∀ k w, Λ k (T₂ w) = surfaceDensityFlux hc ho C₁ ρ (H₁ k).1 w.1) ∧
        ∀ k l, Λ k l = Λ l k := by
  intro m₀ m₁ energy₀ energy₁ hdata
  obtain ⟨minimizer,hT,_,_,_,hFlux,_⟩ :=
    surfaceReducedEnergy_spec hP hTop c hc ho hinner root hroot m₁
      weight₁ hweight₁.continuous hweight₁Pos ρ hρ
  let u₁ := minimizer (T u₀)
  have hBase : T u₀ = T u₁ := (hT (T u₀)).symm
  let part := surfaceWeightedPartition c hc ho m₁ weight₁ ρ hρ
  have hWeak₁ (w : V) (hw : T w = 0) :
      (a).metricFluxIntegral part.metric part.weighted u₁.val w.val = 0 := by
    rw [← hFlux (T u₀) w,hw,map_zero]
  refine ⟨u₁,hBase,hWeak₁,?_⟩
  exact exists_commonLinearizedDN_noncriticalSecond_of_equalData hc ho hp hp₂
    hinner root hroot o lb hlb κ hκ hκo hRef g₀ g₁ weight₀ weight₁
    hweight₀ hweight₁ hweight₀Pos hweight₁Pos ρ hρ u₀ u₁ u₀ hBase rfl
    hF₀ hval₀ hweak₀ hWeak₁ F₀ (hF₀.of_le (by simp)) hval₀ hNC hBoundary hdata

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_commonLinearizedDN_of_smoothNoncriticalSeed
