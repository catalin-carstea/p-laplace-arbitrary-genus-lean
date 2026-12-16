import SurfaceDevelopingTestHilbert
import SurfaceDevelopingAreaSkew

noncomputable section

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal InnerProductSpace

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))
  {O : Set M} (hO : O ⊆ (𝓡∂ 2).interior M)

local notation "V" => (SurfaceCompactSmoothTests O)

include hImm hρ hO in
theorem surfaceDevelopingTestAreaToLp_injective :
    let μ := surfaceDevelopingAreaMeasure c κ ρ
    letI := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hκ ρ
    Injective (surfaceCompactSmoothTestsToLp (O := O) μ) := by
  intro μ
  let _ := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hκ ρ
  apply surfaceCompactSmoothTestsToLp_injective
  intro W hW hWO
  exact surfaceDevelopingAreaMeasure_pos_of_open_interior c hc hκ ρ hImm hρ hW
    (hWO.mono (inter_subset_inter_right W hO))

variable [CompactSpace M]

include horient in
/-- The intrinsic dual-frame endomorphism is skew on the actual compact
smooth test space with its adapted-area L² inner product. -/
theorem surfaceDevelopingDualTestEnd_skew
    (hdet : ∀ j q, q ∈ (c j).domain →
      0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c j).coordinates.symm) q)).det)
    (k : Fin 2) (f g : V) :
    let μ := surfaceDevelopingAreaMeasure c κ ρ
    letI := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hκ ρ
    let hInj := surfaceDevelopingTestAreaToLp_injective c hc κ hκ hImm ρ hρ hO
    letI := surfaceCompactSmoothTestsNorm μ hInj
    letI := surfaceCompactSmoothTestsInnerProduct μ hInj
    let D := surfaceDevelopingDualTestEnd c hc hcover κ hκ hImm hO k
    ⟪D f, g⟫_ℝ = -⟪f, D g⟫_ℝ := by
  intro μ
  let _ := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hκ ρ
  let hInj := surfaceDevelopingTestAreaToLp_injective c hc κ hκ hImm ρ hρ hO
  let _ := surfaceCompactSmoothTestsNorm μ hInj
  let _ := surfaceCompactSmoothTestsInnerProduct μ hInj
  let D := surfaceDevelopingDualTestEnd c hc hcover κ hκ hImm hO k
  change ⟪D f, g⟫_ℝ = -⟪f, D g⟫_ℝ
  rw [surfaceCompactSmoothTests_inner_eq_integral μ hInj (D f) g,
    surfaceCompactSmoothTests_inner_eq_integral μ hInj f (D g)]
  exact integral_surfaceDevelopingDualDerivative_skew c hc horient hcover κ hκ hImm ρ hdet hρ
    f.property.1 g.property.1 f.property.2.1 (f.property.2.2.trans hO)
    (g.property.2.2.trans hO) k

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M] in
/-- Multiplication by any smooth real coefficient is symmetric on this
test space with the real L² pairing. -/
theorem surfaceSmoothMultiplyTestEnd_symmetric
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hInj : Injective (surfaceCompactSmoothTestsToLp (O := O) μ))
    (a : M → ℝ) (ha : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ a) (f g : V) :
    letI := surfaceCompactSmoothTestsNorm μ hInj
    letI := surfaceCompactSmoothTestsInnerProduct μ hInj
    let A := surfaceSmoothMultiplyTestEnd (O := O) a ha
    ⟪A f, g⟫_ℝ = ⟪f, A g⟫_ℝ := by
  let _ := surfaceCompactSmoothTestsNorm μ hInj
  let _ := surfaceCompactSmoothTestsInnerProduct μ hInj
  let A := surfaceSmoothMultiplyTestEnd (O := O) a ha
  change ⟪A f, g⟫_ℝ = ⟪f, A g⟫_ℝ
  rw [surfaceCompactSmoothTests_inner_eq_integral μ hInj (A f) g,
    surfaceCompactSmoothTests_inner_eq_integral μ hInj f (A g)]
  apply integral_congr_ae
  filter_upwards [] with x
  change (a x * f.val x) * g.val x = f.val x * (a x * g.val x)
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingDualTestEnd_skew
#print axioms PLaplaceGenus.surfaceSmoothMultiplyTestEnd_symmetric
