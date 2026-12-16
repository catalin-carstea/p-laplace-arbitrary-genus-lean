import WolffRestrictedChartTestLaw
import WolffChartSobolevGraph
import WolffChartSemiclassicalEstimate

noncomputable section

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff InnerProductSpace

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

/-- Specialize the tested distributional law to the chart values of a
compatible forcing graph and the same physical inverse. -/
theorem restrictedChartGraph_inverse_test
    (μ : Measure M) [IsFiniteMeasure μ]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source)
    (heInt : e.source ⊆ (I).interior M)
    (hArea : Measure.map e.symm ((volume : Measure E).restrict e.target) = μ.restrict e.source)
    {U : ι → Opens E} (i : ι) (hV : (U i : Set E) ⊆ e.target) {D : Set M} (hD : D ⊆ (I).interior M)
    (hPatch : e.symm '' (U i : Set E) ⊆ D)
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ i j, ContMDiff I IR ∞ (a i j))
    (hb : ∀ j, ContMDiff I IR ∞ (b j)) (hd : ContMDiff I IR ∞ d)
    (A : E → (E →L[ℝ] ℝ) →L[ℝ] E) (B : E → E) (C : E → ℝ)
    (hA : ∀ k j, EqOn (transposeTestCoefficient A k j) (a k j ∘ e.symm) (U i))
    (hB : ∀ j, EqOn (fun x => B x j)
      (fun x => b j (e.symm x) - ∑ i, adaptedChartPartial i (a i j ∘ e.symm) x) (U i))
    (hC : EqOn C (d ∘ e.symm) (U i))
    {h : ℝ} (R₀ : Lp ℝ 2 (μ.restrict D) →L[ℝ] Lp ℝ 2 (μ.restrict D))
    (hEq : ∀ (F : Lp ℝ 2 (μ.restrict D)) (f : SurfaceCompactSmoothTests D),
      (∫ x, (R₀ F : M → ℝ) x * ((h^2) • surfaceDevelopingTransposeEnd c hc hcover
        κ hκ hImm hD a b d ha hb hd f).val x ∂(μ.restrict D)) =
          ∫ x, F x * f.val x ∂(μ.restrict D))
    (J : ∀ k, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (U k))
    (hJ : ∀ F, (J i F : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)]
      (F : M → ℝ) ∘ e.symm) :
    ∀ (F : ChartSobolevGraph U 2 J) (q : E), ballOpens q (2*h) ≤ U i →
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ballOpens q (2*h) →
      (∫ x in ballOpens q (2*h), J i (R₀ F.val.1) x *
        (h ^ 2 * divergenceTestExpression A B C φ x)) =
        ∫ x in ballOpens q (2*h), Wkp.value 2 (F.val.2 i) x * φ x := by
  intro F q hq φ hφ hS
  rw [(mem_chartSobolevGraph_iff.mp F.property) i]
  exact restrictedChartTestLaw_of_surfaceTest μ c hc hcover κ hκ hImm e he heInt hArea
    hV hD hPatch a b d ha hb hd A B C hA hB hC (R₀ F.val.1) F.val.1 (hEq F.val.1)
    _ _ (hJ _) (hJ _) q hq φ hφ hS

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.restrictedChartGraph_inverse_test
