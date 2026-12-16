import SurfaceDevelopingVolume
import SurfaceDevelopingDualSmooth

noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 155000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Fintype ι]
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

include hc hcover hκ hImm in
theorem integral_mul_surfaceDevelopingDualDerivative
    {f g : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hfs : tsupport f ⊆ (𝓡∂ 2).interior M) (hg : Continuous g)
    (k : Fin 2) :
    (∫ x, g x * surfaceDevelopingDualDerivative κ k f x ∂surfaceDevelopingAreaMeasure c κ ρ) =
      surfaceDevelopingDualIntegral c κ ρ f g k := by
  have hDf := (contMDiff_surfaceDevelopingDualDerivative_of_tsupport_interior c hc hcover κ hκ hImm hf hfs k).continuous
  have hP : Continuous (fun x => g x * surfaceDevelopingDualDerivative κ k f x) := hg.mul hDf
  rw [integral_surfaceDevelopingAreaMeasure c hc hκ ρ hP]
  unfold surfaceDevelopingDualIntegral
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (c i).domain.isOpen.measurableSet] with q hq
  rw [surfaceDevelopingDualDerivative_eq_chart κ hκ hImm f (c i) (hc i) k
    ((c i).domain_subset_coordinateClosure (hc i) hq)]
  rfl

include hc horient hcover hκ hImm in
/-- Exact integration by parts for the actual intrinsic dual derivatives
and the adapted surface area measure. -/
theorem integral_surfaceDevelopingDualDerivative_skew
    (hdet : ∀ j q, q ∈ (c j).domain →
      0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c j).coordinates.symm) q)).det)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {f g : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g)
    (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ (𝓡∂ 2).interior M) (hgs : tsupport g ⊆ (𝓡∂ 2).interior M)
    (k : Fin 2) :
    (∫ x, surfaceDevelopingDualDerivative κ k f x * g x ∂surfaceDevelopingAreaMeasure c κ ρ) =
      -(∫ x, f x * surfaceDevelopingDualDerivative κ k g x ∂surfaceDevelopingAreaMeasure c κ ρ) := by
  calc
    _ = ∫ x, g x * surfaceDevelopingDualDerivative κ k f x ∂surfaceDevelopingAreaMeasure c κ ρ :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm ..)
    _ = surfaceDevelopingDualIntegral c κ ρ f g k :=
      integral_mul_surfaceDevelopingDualDerivative c hc hcover κ hκ hImm ρ hf hfs hg.continuous k
    _ = -surfaceDevelopingDualIntegral c κ ρ g f k :=
      surfaceDevelopingDualIntegral_skew c hc horient hcover κ hκ hImm hdet ρ hρ hf hg hfc hfs k
    _ = _ := congrArg Neg.neg
      (integral_mul_surfaceDevelopingDualDerivative c hc hcover κ hκ hImm ρ hg hgs hf.continuous k).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_surfaceDevelopingDualDerivative_skew
