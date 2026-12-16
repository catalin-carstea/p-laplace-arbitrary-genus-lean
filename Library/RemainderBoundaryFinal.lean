import RemainderBoundaryArc
import RemainderBoundaryCurve

/-!
# Lemma 12, boundary part, unconditional in the curve bound

`tendsto_rpow_mul_integral_faceMeasure_cgo` with its curve-operator input `hScurve` discharged by
`FiniteRankCorrection.exists_lintegral_Sop_curve_le` (`RemainderBoundaryCurve.lean`).
-/

open Set Filter Function MeasureTheory Complex Metric Bornology TopologicalSpace
open scoped Manifold Topology ENNReal NNReal ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

namespace SurfacePushIn

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  {hA : OrientedSurfaceCover c} {ψ : M → M}
  {U : Opens M} {hU : range ψ ⊆ (U : Set M)} {Q : OpenConformalDensity c U}
  {ι' : Type*} {F : HolChartFamily (ConformalOpen hA Q) ι'} {X : Set (ConformalOpen hA Q)}

open HolChartFamily HolChartFamily.ParametrixData DegeneratePhase in
theorem tendsto_rpow_mul_integral_faceMeasure_cgo' [Fintype ι] [Fintype ι'] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) (hF : F.covers X)
    (hψX : ∀ x, toY hA hU x ∈ interior X) (hX : IsCompact X)
    {Φ : ConformalOpen hA Q → ℂ} (hΦ : F.IsOscillatingPhase X Φ) {D D' : F.ParametrixData X}
    (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel) (hR : RT.SmoothWeights)
    (q a : F.SliceSpace X) {r : ℂ → F.SliceSpace X}
    (hr : ∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT q k (a + r k)) {Dg : ℝ}
    (hD : 7 / 3 < Dg) (data : ∀ i, F.ChartPlanarData X Φ (sliceExt (q * a)) Dg i)
    (N : SurfaceConductivityDensity c) {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρp : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    {ρ : ℂ → M → ℂ} {ρY : ℂ → ConformalOpen hA Q → ℂ}
    (hρ : ∀ k x, ρ k x = ρY k (toY hA hU x))
    (hρY : ∀ᶠ k in cobounded ℂ, ∀ i, ∀ z ∈ F.coreSlice X i,
      ρY k ((F.chart i).symm z) = sliceExt (r k) i z)
    (hρs : ∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (ρ k))
    :
    Tendsto (fun k : ℂ => ‖k‖ ^ (2 / Dg) * ∫ x, ‖ρ k x‖ ∂(faceMeasure N s₁ s₂ ρp))
      (cobounded ℂ) (𝓝 0) := by
  have : IsManifold 𝓘(ℂ, ℂ) 1 (ConformalOpen hA Q) :=
    IsManifold.of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  exact tendsto_rpow_mul_integral_faceMeasure_cgo hψ hinj hbij hF hψX hX hΦ RS RT hR q a hr hD data
    N hs₁ hs₂ hs₁pos ρp hρ hρY hρs
    fun j γ lo hi κ Λ hab hγ hγs => RS.exists_lintegral_Sop_curve_le hX hab hγ hγs

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.SurfacePushIn.tendsto_rpow_mul_integral_faceMeasure_cgo'
