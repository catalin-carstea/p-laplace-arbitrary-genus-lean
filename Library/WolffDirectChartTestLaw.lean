import WolffInverseSheetTestPairing
import WolffInverseSheetAreaRestriction

noncomputable section

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology Distributions ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

/-- The same physical L² solution and forcing satisfy the direct local
scaled distributional law on every full ball of one adapted sheet. -/
theorem directChartTestLaw_of_surfaceTest
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {ι : Type*}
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
    (A : E → (E →L[ℝ] ℝ) →L[ℝ] E) (B : E → E)
    (hA : ∀ i j, EqOn (transposeTestCoefficient A i j) (a i j ∘ e.symm) V)
    (hB : ∀ j, EqOn (fun x => B x j)
      (fun x => b j (e.symm x) - ∑ i, adaptedChartPartial i (a i j ∘ e.symm) x) V)
    {h : ℝ} (u F : Lp ℝ 2 μ)
    (hEq : ∀ f : SurfaceCompactSmoothTests D,
      ⟪u, surfaceCompactSmoothTestsToLp μ
        ((h ^ 2) • surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hD a b d ha hb hd f)⟫_ℝ =
      ⟪F, surfaceCompactSmoothTestsToLp μ f⟫_ℝ)
    (w G : E → ℝ)
    (hw : w =ᵐ[(volume : Measure E).restrict V] (u : M → ℝ) ∘ e.symm)
    (hG : G =ᵐ[(volume : Measure E).restrict V] (F : M → ℝ) ∘ e.symm) :
    ∀ q : E, ball q (2*h) ⊆ (V : Set E) →
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball q (2*h) →
      (∫ x in ball q (2*h), w x * (h ^ 2 * divergenceTestExpression A B (d ∘ e.symm) φ x)) =
        ∫ x in ball q (2*h), G x * φ x := by
  intro q hq φ hφ hφs
  let O : Opens E := ⟨ball q (2*h),isOpen_ball⟩
  have hO : (O : Set E) ⊆ e.target := hq.trans hV
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall q (2*h)).of_isClosed_subset (isClosed_tsupport φ)
      (hφs.trans ball_subset_closedBall)
  let ψ : 𝓓(O, ℝ) := ⟨φ,hφ,hφc,hφs⟩
  have hOpen : IsOpen (e.symm '' (O : Set E)) :=
    e.isOpen_image_symm_of_subset_target O.isOpen hO
  have hMeas : AEMeasurable e.symm ((volume : Measure E).restrict O) :=
    (e.continuousOn_invFun.mono hO).aemeasurable O.isOpen.measurableSet
  have hLaw := inverseSheet_scaled_distribution_of_surfaceTest c hc hcover κ hκ hImm
    e he heInt hO hD ((image_mono hq).trans hPatch) hOpen.measurableSet hMeas
    (map_inverseSheet_area_restrict μ e hArea hO) a b d ha hb hd A B
    (fun i j => (hA i j).mono hq) (fun j => (hB j).mono hq) h u F hEq ψ
  have hμ : (volume : Measure E).restrict O ≤ (volume : Measure E).restrict V :=
    Measure.restrict_mono_set _ hq
  calc
    _ = ∫ x in O, u (e.symm x) * (h ^ 2 * divergenceTestExpression A B (d ∘ e.symm) φ x) :=
      integral_congr_ae ((hw.filter_mono (ae_mono hμ)).mono fun x hx => congrArg (· * _) hx)
    _ = ∫ x in O, F (e.symm x) * φ x := hLaw
    _ = _ := integral_congr_ae ((hG.filter_mono (ae_mono hμ)).mono
      fun x hx => congrArg (· * φ x) hx.symm)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.directChartTestLaw_of_surfaceTest
