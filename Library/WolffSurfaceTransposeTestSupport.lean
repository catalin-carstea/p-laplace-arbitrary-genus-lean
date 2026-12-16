import WolffPhysicalRightInverseTestAdapter
import SurfaceDevelopingChartTranspose

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Manifold ContDiff Topology

namespace PLaplaceGenus.Wolff

theorem surfaceCompactSmoothTestsToLp_ae_zero_off
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {D U : Set M}
    (f : SurfaceCompactSmoothTests D) (hU : tsupport f.val ⊆ U) :
    ∀ᵐ x ∂μ, x ∉ U → surfaceCompactSmoothTestsToLp μ f x = 0 := by
  filter_upwards [surfaceCompactSmoothTestsToLp_ae μ f] with x hx hOut
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport (fun hxS => hOut (hU hxS))

/-- The actual developing formal transpose of a chart-supported test
remains supported on the same physical sheet, including the factor h²
used by the restricted H⁴ inverse. -/
theorem surfaceDevelopingTransposeTestLp_ae_zero_off
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {D U : Set M}
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → ChartPlane) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ChartPlane) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ChartPlane) κ x))
    (hD : D ⊆ (𝓡∂ 2).interior M)
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ i j, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (a i j))
    (hb : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (b i))
    (hd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ d)
    (h : ℝ) (f : SurfaceCompactSmoothTests D) (hU : tsupport f.val ⊆ U) :
    ∀ᵐ x ∂μ, x ∉ U →
      surfaceCompactSmoothTestsToLp μ
        ((h ^ 2) • surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hD a b d ha hb hd f) x = 0 := by
  let P := surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hD a b d ha hb hd
  have hP : tsupport (P f).val ⊆ tsupport f.val :=
    tsupport_surfaceDevelopingTransposeEnd_subset c hc hcover κ hκ hImm hD a b d ha hb hd f
  have hs : tsupport (((h ^ 2) • P f).val) ⊆ tsupport (P f).val := by
    change tsupport (fun x => (h ^ 2) * (P f).val x) ⊆ tsupport (P f).val
    exact tsupport_mul_subset_right
  exact surfaceCompactSmoothTestsToLp_ae_zero_off _ (hs.trans (hP.trans hU))

#print axioms surfaceCompactSmoothTestsToLp_ae_zero_off
#print axioms surfaceDevelopingTransposeTestLp_ae_zero_off
end PLaplaceGenus.Wolff
