import WolffInverseSheetFormalTest
import WolffInverseSheetDivergenceTest
import WolffSurfaceTransposeChartRead

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology Distributions ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The Hilbert test pairing reads the integral against the same smooth
test representative on every restricted developing measure. -/
theorem surfaceCompactSmoothTests_inner_eq_integral
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (u : Lp ℝ 2 μ) {D : Set M} (f : SurfaceCompactSmoothTests D) :
    ⟪u, surfaceCompactSmoothTestsToLp μ f⟫_ℝ = ∫ y, f.val y * u y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [surfaceCompactSmoothTestsToLp_ae μ f] with y hy
  rw [hy]
  rfl

/-- A test supported on a physical patch pairs by Lebesgue integration
on its inverse sheet when the developing area has unit chart density. -/
theorem surfaceCompactSmoothTests_inner_inverseSheet
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (u : Lp ℝ 2 μ) {P D : Set M} (hP : MeasurableSet P)
    {O : Opens E} (r : E → M)
    (hr : AEMeasurable r ((volume : Measure E).restrict O))
    (hArea : Measure.map r ((volume : Measure E).restrict O) = μ.restrict P)
    (f : SurfaceCompactSmoothTests D) (hSupp : tsupport f.val ⊆ P) :
    ⟪u, surfaceCompactSmoothTestsToLp μ f⟫_ℝ =
      ∫ x in (O : Set E), f.val (r x) * u (r x) := by
  rw [surfaceCompactSmoothTests_inner_eq_integral]
  calc
    _ = ∫ y in P, f.val y * u y ∂μ := by
      rw [← integral_indicator hP]
      congr 1
      funext y
      change f.val y * u y = P.indicator (fun x => f.val x * u x) y
      by_cases hy : y ∈ P
      · rw [Set.indicator_of_mem hy]
      · have hzero : f.val y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hSupp h))
        rw [Set.indicator_of_notMem hy, hzero, zero_mul]
    _ = _ := by
      rw [← hArea]
      exact integral_map hr
        (f.property.1.continuous.measurable.mul (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable

variable [T2Space M] [IsManifold I ∞ M]

/-- The actual surface law with its scaled formal transpose gives the
local divergence-form law on every inverse sheet inside the test region. -/
theorem inverseSheet_scaled_distribution_of_surfaceTest
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {ι : Type*}
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source)
    (heInt : e.source ⊆ (I).interior M)
    {O : Opens E} (hO : (O : Set E) ⊆ e.target)
    {D : Set M} (hD : D ⊆ (I).interior M)
    (hPatch : e.symm '' (O : Set E) ⊆ D)
    (hMeas : MeasurableSet (e.symm '' (O : Set E)))
    (heMeas : AEMeasurable e.symm ((volume : Measure E).restrict O))
    (hArea : Measure.map e.symm ((volume : Measure E).restrict O) =
      μ.restrict (e.symm '' (O : Set E)))
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ i j, ContMDiff I IR ∞ (a i j))
    (hb : ∀ j, ContMDiff I IR ∞ (b j)) (hd : ContMDiff I IR ∞ d)
    (A : E → (E →L[ℝ] ℝ) →L[ℝ] E) (B : E → E)
    (hA : ∀ i j, EqOn (transposeTestCoefficient A i j) (a i j ∘ e.symm) O)
    (hB : ∀ j, EqOn (fun x => B x j)
      (fun x => b j (e.symm x) - ∑ i, adaptedChartPartial i (a i j ∘ e.symm) x) O)
    (h : ℝ) (u F : Lp ℝ 2 μ)
    (hEq : ∀ f : SurfaceCompactSmoothTests D,
      ⟪u, surfaceCompactSmoothTestsToLp μ
        ((h ^ 2) • surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hD a b d ha hb hd f)⟫_ℝ =
      ⟪F, surfaceCompactSmoothTestsToLp μ f⟫_ℝ) :
    ∀ φ : 𝓓(O, ℝ),
      (∫ x in (O : Set E),
        u (e.symm x) * (h ^ 2 * divergenceTestExpression A B (d ∘ e.symm) φ x)) =
      ∫ x in (O : Set E), F (e.symm x) * φ x := by
  intro φ
  obtain ⟨f,hSupp,hRead⟩ :=
    exists_surfaceCompactSmoothTests_inverseSheet_lift κ hκ e he hO hPatch φ
  let P := surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hD a b d ha hb hd
  have hfS : tsupport f.val ⊆ e.symm '' (O : Set E) :=
    hSupp.trans (image_mono φ.tsupport_subset)
  have hPS : tsupport (((h ^ 2) • P f).val) ⊆ e.symm '' (O : Set E) := by
    change tsupport (fun x => h ^ 2 * (P f).val x) ⊆ _
    exact tsupport_mul_subset_right.trans
      ((tsupport_surfaceDevelopingTransposeEnd_subset c hc hcover κ hκ hImm hD a b d ha hb hd f).trans hfS)
  have hLaw := hEq f
  change ⟪u, surfaceCompactSmoothTestsToLp μ ((h ^ 2) • P f)⟫_ℝ = _ at hLaw
  rw [surfaceCompactSmoothTests_inner_inverseSheet u hMeas _ heMeas hArea _ hPS,
    surfaceCompactSmoothTests_inner_inverseSheet F hMeas _ heMeas hArea _ hfS] at hLaw
  have hCov : (univ : Set M) ⊆ ⋃ i, (c i).source := by
    rw [← hcover]
    exact iUnion_mono fun i => (c i).innerSource_subset_source
  have hSmooth (g : M → ℝ) (hg : ContMDiff I IR ∞ g) :
      ContDiffOn ℝ ∞ (g ∘ e.symm) O :=
    (contDiffOn_developingBranch_vector_read c hc hCov κ hκ hImm e he heInt g hg).mono hO
  have hFlat := surfaceDevelopingTransposeEnd_inverseSheet_read c hc hcover κ hκ hImm
    e he heInt hD a b d ha hb hd f (φ : E → ℝ) hRead
  have hDiv := cartesianTranspose_eq_divergenceTestOn O.isOpen
    (fun i j => a i j ∘ e.symm) (fun j => b j ∘ e.symm) (d ∘ e.symm) A B
    (fun i j => hSmooth _ (ha i j)) (fun j => hSmooth _ (hb j)) hA hB (φ : E → ℝ) φ.contDiff
  calc
    _ = ∫ x in (O : Set E), (((h ^ 2) • P f).val (e.symm x)) * u (e.symm x) := by
      apply setIntegral_congr_fun O.isOpen.measurableSet
      intro x hx
      have heq : (P f).val (e.symm x) = divergenceTestExpression A B (d ∘ e.symm) φ x :=
        (hFlat (hO hx)).trans (hDiv hx)
      change _ = (h ^ 2 * (P f).val (e.symm x)) * u (e.symm x)
      rw [heq, mul_comm]
    _ = ∫ x in (O : Set E), f.val (e.symm x) * F (e.symm x) := hLaw
    _ = _ := by
      apply setIntegral_congr_fun O.isOpen.measurableSet
      intro x hx
      change f.val (e.symm x) * F (e.symm x) = F (e.symm x) * φ x
      rw [show f.val (e.symm x) = φ x from hRead (hO hx), mul_comm]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.surfaceCompactSmoothTests_inner_inverseSheet
#print axioms PLaplaceGenus.Wolff.inverseSheet_scaled_distribution_of_surfaceTest
