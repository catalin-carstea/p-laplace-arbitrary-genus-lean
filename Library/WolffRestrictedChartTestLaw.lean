import WolffDirectChartTestLaw
import WolffDevelopingWindowAtlas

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

/-- Read an inverse on the restricted physical measure in a nested
window of a larger adapted sheet. -/
theorem restrictedChartTestLaw_of_surfaceTest
    (μ : Measure M) [IsFiniteMeasure μ]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source)
    (heInt : e.source ⊆ (I).interior M)
    (hArea : Measure.map e.symm ((volume : Measure E).restrict e.target) = μ.restrict e.source)
    {V : Opens E} (hV : (V : Set E) ⊆ e.target) {D : Set M} (hD : D ⊆ (I).interior M)
    (hPatch : e.symm '' (V : Set E) ⊆ D)
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ i j, ContMDiff I IR ∞ (a i j))
    (hb : ∀ j, ContMDiff I IR ∞ (b j)) (hd : ContMDiff I IR ∞ d)
    (A : E → (E →L[ℝ] ℝ) →L[ℝ] E) (B : E → E) (C : E → ℝ)
    (hA : ∀ i j, EqOn (transposeTestCoefficient A i j) (a i j ∘ e.symm) V)
    (hB : ∀ j, EqOn (fun x => B x j)
      (fun x => b j (e.symm x) - ∑ i, adaptedChartPartial i (a i j ∘ e.symm) x) V)
    (hC : EqOn C (d ∘ e.symm) V)
    {h : ℝ} (u F : Lp ℝ 2 (μ.restrict D))
    (hEq : ∀ f : SurfaceCompactSmoothTests D,
      (∫ x, u x * ((h^2) • surfaceDevelopingTransposeEnd c hc hcover
        κ hκ hImm hD a b d ha hb hd f).val x ∂(μ.restrict D)) =
          ∫ x, F x * f.val x ∂(μ.restrict D))
    (w G : E → ℝ)
    (hw : w =ᵐ[(volume : Measure E).restrict V] (u : M → ℝ) ∘ e.symm)
    (hG : G =ᵐ[(volume : Measure E).restrict V] (F : M → ℝ) ∘ e.symm) :
    ∀ q : E, ball q (2*h) ⊆ (V : Set E) →
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball q (2*h) →
      (∫ x in ball q (2*h), w x * (h ^ 2 * divergenceTestExpression A B C φ x)) =
        ∫ x in ball q (2*h), G x * φ x := by
  let g := developingWindowBranch e V
  have hgT : g.target = (V : Set E) := developingWindowBranch_target e V hV
  have hgS : g.source = e.symm '' (V : Set E) := developingWindowBranch_source e V hV
  have hgSub : g.source ⊆ e.source := by
    rw [hgS]
    rintro _ ⟨q,hq,rfl⟩
    exact e.map_target (hV hq)
  have hMeasure : Measure.map g.symm ((volume : Measure E).restrict g.target) =
      (μ.restrict D).restrict g.source := by
    rw [map_developingWindowBranch e V hV hArea,
      Measure.restrict_restrict g.open_source.measurableSet,inter_eq_left.mpr (hgS ▸ hPatch)]
  have hInner (f : SurfaceCompactSmoothTests D) :
      ⟪u, surfaceCompactSmoothTestsToLp (μ.restrict D)
        ((h ^ 2) • surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hD a b d ha hb hd f)⟫_ℝ =
      ⟪F, surfaceCompactSmoothTestsToLp (μ.restrict D) f⟫_ℝ := by
    rw [surfaceCompactSmoothTests_inner_eq_integral,surfaceCompactSmoothTests_inner_eq_integral]
    simpa only [mul_comm] using hEq f
  have hLaw := directChartTestLaw_of_surfaceTest c hc hcover κ hκ hImm g
    (fun x hx => he (hgSub hx)) (hgSub.trans heInt) hMeasure (le_of_eq hgT.symm)
    hD hPatch a b d ha hb hd A B hA hB u F hInner w G hw hG
  intro q hq φ hφ hs
  refine Eq.trans (integral_congr_ae ?_) (hLaw q hq φ hφ hs)
  filter_upwards [ae_restrict_mem (isOpen_ball : IsOpen (ball q (2*h))).measurableSet] with x hx
  unfold divergenceTestExpression
  rw [hC (hq hx)]
  rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.restrictedChartTestLaw_of_surfaceTest
