import RemainderSmallCGOFlow
import RemainderSmallJacobian

/-!
# `hμ` for the CGO remainders on `M` (Lemma 12, interior part)

`exists_surfaceCGO_bulk_small_of_flowRep` : the CGO family of `exists_surfaceCGO_of_flowRep`
(Lemma 6 on `M`), whose remainder `ρ` additionally satisfies
`|k|^{2/Dg} ∫ |ρ_k| d(bulkMeasure g ρp) → 0` as soon as the datum `q a` (with `q` the Liouville
potential of the constructed conformal factor `S`) has per-chart planar data with `Dg > 7/3`
(`ChartPlanarData`, the hypothesis of the interior conclusion of Lemma 12).

Residual inputs (hypotheses): `RT.SmoothWeights` and the planar data (as in Lemma 12, interior).
The comparison of the bulk measure with the slice measures is proved
(`exists_sliceComparison_bulkMeasure`, `exists_bulkReading_jacobian`).
-/

open Set Filter Function Metric TopologicalSpace Topology Bornology Complex Matrix MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

namespace SurfacePushIn

open ConformalFactorExtension

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c)
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

variable {ι' : Type*} [Fintype ι'] {F : HolChartFamily (ConformalOpen hA Q) ι'}
  {X : Set (ConformalOpen hA Q)}

open HolChartFamily HolChartFamily.ParametrixData in
/-- **`hμ` for the CGO remainders.** -/
theorem exists_surfaceCGO_bulk_small_of_flowRep [CompactSpace M] [Fintype ι] [MeasurableSpace M]
    [BorelSpace M]
    (hemb : IsClosedEmbedding ψ) (hrep : PushInFlowRep ψ)
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    (hX : IsCompact X) (hF : F.covers X) (hψX : ∀ x, toY hA hU x ∈ interior X)
    {D D' : F.ParametrixData X} (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel)
    {Φ : ConformalOpen hA Q → ℂ} (hΦ : F.IsOscillatingPhase X Φ)
    {aY : ConformalOpen hA Q → ℂ} (ha : ∀ j, DifferentiableOn ℂ (F.ofFun aY j) (F.chart j).target)
    {Ns : SurfaceConductivityDensity c} (hNs : Ns.IsSmooth c)
    (hNN : ∀ k, ∀ q ∈ (c k).domain, N.coeff k q = Ns.coeff k q)
    {s : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) (hspos : ∀ x, 0 < s x)
    {C : SurfaceConductivityDensity c} (hC : C.IsScalarMultiple Ns s)
    (hR : RT.SmoothWeights) (g : SurfaceMetricInCharts c)
    (ρp : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) {Dg : ℝ} (hD : 7 / 3 < Dg) :
    ∃ S : ConformalOpen hA Q → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target) ∧
      (∀ y, 0 < S y) ∧ (∀ x, S (toY hA hU x) = s x) ∧
    ∃ (u ρ : ℂ → M → ℂ) (ρY : ℂ → ConformalOpen hA Q → ℂ),
      (∀ k x, u k x = cexp (k * Φ (toY hA hU x)) * (aY (toY hA hU x) + ρ k x)) ∧
      (∀ k x, ρ k x = ρY k (toY hA hU x)) ∧
      (∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (u k)) ∧
      (∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (ρ k)) ∧
      (∀ᶠ k in cobounded ℂ, ∀ i, ∀ q ∈ (c i).domain,
        chartDivergence (fun x => C.coeff i x *ᵥ
          surfaceChartCovector (fun y => (u k y).re / s y) (c i) x) q = 0 ∧
        chartDivergence (fun x => C.coeff i x *ᵥ
          surfaceChartCovector (fun y => (u k y).im / s y) (c i) x) q = 0) ∧
      (∀ ε > 0, ∀ᶠ k in cobounded ℂ, ∀ x, ‖ρ k x‖ ≤ ε) ∧
      (∀ j (K : Set ℂ), IsCompact K → K ⊆ F.interiorSlice X j → ∀ ε > 0,
        ∀ᶠ k in cobounded ℂ, ∀ z ∈ K,
          ‖fderiv ℝ (fun w => ρY k ((F.chart j).symm w)) z‖ ≤ ε * ‖k‖) ∧
      ((∀ i, F.ChartPlanarData X Φ
          (sliceExt (sliceRestr' F hX (F.cgoPotential S) * sliceRestr' F hX (F.ofFun aY))) Dg i) →
        Tendsto (fun k : ℂ => ‖k‖ ^ (2 / Dg) * ∫ x, ‖ρ k x‖ ∂(bulkMeasure g ρp))
          (cobounded ℂ) (𝓝 0)) := by
  obtain ⟨S, hS, hSpos, hSs, u, ρ, ρY, hu, hρ, hus, hρs, heq, hsup, hgrad, r, hr, hrel⟩ :=
    exists_surfaceCGO_slice_of_flowRep hA hψ hinj hint hbij hor N hU hemb hrep hQ hX hF hψX RS RT
      hΦ ha hNs hNN hs hspos hC
  refine ⟨S, hS, hSpos, hSs, u, ρ, ρY, hu, hρ, hus, hρs, heq, hsup, hgrad, fun data => ?_⟩
  obtain ⟨τ', hτ, hτc, hdet⟩ := exists_bulkReading_jacobian (F := F) (hU := hU) hψ hbij
  obtain ⟨Cc, hCc, hcmp⟩ := exists_sliceComparison_bulkMeasure g ρp hψ.continuous hinj hF hψX
    τ' hτ hτc hdet
  exact tendsto_rpow_mul_integral_of_planar hX hΦ RS RT hR _ _ hr hD data hcmp hCc hρ
    (hρs.mono fun k hk => hk.continuous.measurable) hrel

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.SurfacePushIn.exists_surfaceCGO_bulk_small_of_flowRep
