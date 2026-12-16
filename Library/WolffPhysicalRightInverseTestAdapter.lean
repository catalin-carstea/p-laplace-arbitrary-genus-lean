import WolffSurfaceRemainderGraphBound
import SurfaceDevelopingTestHilbert

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem physicalRightInverse_inner_test
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {D : Set M}
    (u : Lp ℝ 2 μ) (f : SurfaceCompactSmoothTests D) :
    ⟪u, surfaceCompactSmoothTestsToLp μ f⟫_ℝ =
      ∫ x, (u : M → ℝ) x * f.val x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [surfaceCompactSmoothTestsToLp_ae μ f] with x hx
  simp [hx, mul_comm]

/-- The restricted physical H⁴ inverse's integral identity is exactly
the real L² pairing required by the developing correction. -/
theorem physicalRightInverse_test_pairing
    {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {D : Set M} {Ω : ι → Opens E}
    {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    (R₄ : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph Ω 4 J) (h : ℝ)
    (P : Module.End ℝ (SurfaceCompactSmoothTests D))
    (hPhys : ∀ F (f : SurfaceCompactSmoothTests D),
      (∫ x, ((R₄ F).val.1 : M → ℝ) x * ((h ^ 2) • P f).val x ∂μ) =
        ∫ x, (F.val.1 : M → ℝ) x * f.val x ∂μ) :
    ∀ F (f : SurfaceCompactSmoothTests D),
      ⟪(R₄ F).val.1, surfaceCompactSmoothTestsToLp μ ((h ^ 2) • P f)⟫_ℝ =
        ⟪F.val.1, surfaceCompactSmoothTestsToLp μ f⟫_ℝ := by
  intro F f
  exact (physicalRightInverse_inner_test (R₄ F).val.1 ((h ^ 2) • P f)).trans
    ((hPhys F f).trans (physicalRightInverse_inner_test F.val.1 f).symm)

/-- The semiclassical bound of the restricted H⁴ inverse persists in the
normalized graph norm used by the contraction. -/
theorem physicalRightInverse_normalized_bound
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M} {Ω V : ι → Opens E}
    {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    {K : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (V i)}
    (R₄ : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph V 4 K)
    {h C : ℝ} (hh : 0 < h)
    (hR : ∀ F, Real.sqrt (chartSobolevGraphNormSq h (R₄ F)) ≤
      (C / h) * Real.sqrt (chartSobolevGraphNormSq h F)) :
    ∀ F, normalizedSurfaceGraphNorm h (R₄ F) ≤ (C / h) * normalizedSurfaceGraphNorm h F := by
  intro F
  unfold normalizedSurfaceGraphNorm
  calc
    _ ≤ h⁻¹ * ((C / h) * Real.sqrt (chartSobolevGraphNormSq h F)) :=
      mul_le_mul_of_nonneg_left (hR F) (inv_nonneg.mpr hh.le)
    _ = _ := by ring

#print axioms physicalRightInverse_test_pairing
#print axioms physicalRightInverse_normalized_bound
end PLaplaceGenus.Wolff
