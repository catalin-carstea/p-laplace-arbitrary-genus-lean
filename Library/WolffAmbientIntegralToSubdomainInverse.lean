import WolffAmbientToSubdomainTestedInverse
import WolffPhysicalRightInverseCrossMeasureNorm

noncomputable section

open Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped InnerProductSpace Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2

set_option maxHeartbeats 1500000 in
set_option linter.defProp false in
/-- Keep the same compact smooth tests while passing the mixed-measure
physical graph inverse and its integral identity to the subtype graph. -/
def ambientIntegralToSubdomainTestedInverse
    {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Fintype ι] [ChartedSpace H M]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (D U G : Opens M)
    (hDU : D ≤ U) (hUG : U ≤ G) (hDG : D ≤ G)
    {Ω V : ι → Opens E}
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ U) V)
    (read : ι → E → M)
    (hA : ∀ i, EqOn (read i) (Subtype.val ∘ A.read i) (V i))
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i))
    (K : ∀ i, Lp ℝ 2 (μ.restrict G) →L[ℝ] ChartValue (V i))
    (hK : ∀ u i, (K i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (V i)]
      (u : M → ℝ) ∘ read i)
    (S : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph V 4 K)
    {h C : ℝ} (hh : 0 < h)
    (P : Module.End ℝ (SurfaceCompactSmoothTests (D : Set M)))
    (hS : ∀ f, Real.sqrt (chartSobolevGraphNormSq h (S f)) ≤
      (C / h) * Real.sqrt (chartSobolevGraphNormSq h f))
    (hTest : ∀ f (t : SurfaceCompactSmoothTests (D : Set M)),
      (∫ x, ((lpMeasureRestrictionL (Measure.restrict_mono_set μ hDG)
        (S f).val.1) : M → ℝ) x * ((h^2) • P t).val x ∂(μ.restrict D)) =
        ∫ x, (f.val.1 : M → ℝ) x * t.val x ∂(μ.restrict D)) :=
  let ϕ (t : SurfaceCompactSmoothTests (D : Set M)) := surfaceCompactSmoothTestsToLp (O := (D : Set M)) (μ.restrict D) t
  let ψ (t : SurfaceCompactSmoothTests (D : Set M)) := surfaceCompactSmoothTestsToLp (O := (D : Set M)) (μ.restrict D) ((h^2) • P t)
  have hNorm (f : ChartSobolevGraph Ω 2 J) :
      normalizedSurfaceGraphNorm h (S f) ≤ (C / h) * normalizedSurfaceGraphNorm h f :=
    physicalRightInverse_normalized_bound_of_measures S hh hS f
  have hInner (f : ChartSobolevGraph Ω 2 J) (t : SurfaceCompactSmoothTests (D : Set M)) :
      ⟪lpMeasureRestrictionL (Measure.restrict_mono_set μ hDG) (S f).val.1, ψ t⟫_ℝ =
        ⟪f.val.1, ϕ t⟫_ℝ := by
    let ν := μ.restrict D
    let v : Lp ℝ 2 ν := lpMeasureRestrictionL (Measure.restrict_mono_set μ hDG) (S f).val.1
    let z : Lp ℝ 2 ν := f.val.1
    let tP : SurfaceCompactSmoothTests (D : Set M) := (h^2) • P t
    have hv : ⟪v, ψ t⟫_ℝ = ∫ x, (v : M → ℝ) x * tP.val x ∂ν :=
      physicalRightInverse_inner_test (μ := ν) (D := (D : Set M)) v tP
    have hz : ⟪z, ϕ t⟫_ℝ = ∫ x, (z : M → ℝ) x * t.val x ∂ν :=
      physicalRightInverse_inner_test (μ := ν) (D := (D : Set M)) z t
    have hDtest : (∫ x, (v : M → ℝ) x * tP.val x ∂ν) =
        ∫ x, (z : M → ℝ) x * t.val x ∂ν := hTest f t
    exact hv.trans (hDtest.trans hz.symm)

  exists_ambientToSubdomainTestedInverse μ D U hDU hUG A read hA J K hK S ϕ ψ hh hNorm hInner

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.ambientIntegralToSubdomainTestedInverse
