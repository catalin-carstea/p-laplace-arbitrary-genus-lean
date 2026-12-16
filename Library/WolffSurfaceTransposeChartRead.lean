import WolffSurfaceTransposeTestSupport
import WolffDevelopingChartTestLift

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Manifold ContDiff Topology

namespace PLaplaceGenus.Wolff

theorem surfaceCompactSmoothTestsToLp_developing_read
    {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {D : Set M} {Ω : ι → Opens ChartPlane}
    (A : DevelopingScalarAtlas μ Ω) (i : ι) (f : SurfaceCompactSmoothTests D) :
    (surfaceCompactSmoothTestsToLp μ f : M → ℝ) ∘ A.read i
      =ᵐ[(volume : Measure ChartPlane).restrict (Ω i)] f.val ∘ A.read i := by
  have hMap : (surfaceCompactSmoothTestsToLp μ f : M → ℝ) =ᵐ[
      Measure.map (A.read i) ((volume : Measure ChartPlane).restrict (Ω i))] f.val := by
    rw [(A.chartMeasure i).map_eq]
    exact ae_mono Measure.restrict_le_self (surfaceCompactSmoothTestsToLp_ae μ f)
  exact ae_of_ae_map (A.chartMeasure i).aemeasurable hMap

/-- Read the actual formal transpose in the L² class paired with the
restricted H⁴ inverse, on a developing sheet with unit area density. -/
theorem surfaceDevelopingTransposeTestLp_adapted_read
    {M ι ν : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {D : Set M} {Ω : ι → Opens ChartPlane}
    (A : DevelopingScalarAtlas μ Ω) (i : ι)
    (c : ν → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ j, (c j).innerSource) = univ)
    (κ : M → ChartPlane) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ChartPlane) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ChartPlane) κ x))
    (hD : D ⊆ (𝓡∂ 2).interior M) (j : ν)
    (hDom : Ω i ≤ (c j).domain)
    (hRead : EqOn (A.read i) (c j).coordinates.symm (Ω i))
    (hUnit : ∀ x ∈ Ω i, surfaceDevelopingAreaDensity κ (c j) x = 1)
    (hdet : ∀ x ∈ (c j).domain,
      0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c j).coordinates.symm) x)).det)
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ k l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (a k l))
    (hb : ∀ k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (b k))
    (hd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ d)
    (h : ℝ) (f : SurfaceCompactSmoothTests D) (η : ChartPlane → ℝ)
    (hη : EqOn (fun x => surfaceDevelopingAreaDensity κ (c j) x *
      f.val ((c j).coordinates.symm x)) η (c j).domain) :
    (surfaceCompactSmoothTestsToLp μ
        ((h ^ 2) • surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hD a b d ha hb hd f)
      : M → ℝ) ∘ A.read i =ᵐ[(volume : Measure ChartPlane).restrict (Ω i)]
        fun x => h ^ 2 * surfaceDevelopingChartTranspose κ (c j) a b d η x := by
  let P := surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hD a b d ha hb hd
  have hP := surfaceDevelopingTransposeEnd_density_read c hc hcover κ hκ hImm hD j hdet
    a b d ha hb hd f η hη
  filter_upwards [surfaceCompactSmoothTestsToLp_developing_read A i ((h ^ 2) • P f),
    ae_restrict_mem (Ω i).isOpen.measurableSet] with x hx hmem
  change (surfaceCompactSmoothTestsToLp μ ((h ^ 2) • P f) : M → ℝ) (A.read i x) =
    h ^ 2 * surfaceDevelopingChartTranspose κ (c j) a b d η x
  rw [show (surfaceCompactSmoothTestsToLp μ ((h ^ 2) • P f) : M → ℝ) (A.read i x) =
    h ^ 2 * (P f).val (A.read i x) from hx, hRead hmem]
  have hEq := hP (hDom hmem)
  change surfaceDevelopingAreaDensity κ (c j) x * (P f).val ((c j).coordinates.symm x) =
    surfaceDevelopingChartTranspose κ (c j) a b d η x at hEq
  rw [hUnit x hmem, one_mul] at hEq
  exact congrArg ((h ^ 2) * ·) hEq

#print axioms surfaceCompactSmoothTestsToLp_developing_read
#print axioms surfaceDevelopingTransposeTestLp_adapted_read
end PLaplaceGenus.Wolff
