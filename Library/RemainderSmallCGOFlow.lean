import ConformalFactorExtension
import RemainderSmallCGO

/-!
# Lemma 6 on `M` with the flow representation, exporting the slice reading of the remainder

`exists_surfaceCGO_slice_of_flowRep` : `exists_surfaceCGO_of_flowRep` together with the conformal
factor `S`, the Lemma 6 fixed point `r` on the slice space and `ρY k ∘ (chart i)⁻¹ = sliceExt (r k) i`
on the core slices.
-/

open Set Filter Function Metric TopologicalSpace Topology Bornology Complex Matrix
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
/-- **Lemma 6 on `M`, with the conformal factor `S` constructed.** `exists_surfaceCGO` with the
premise (`S` smooth positive on `Y` with `S ∘ ψ = s`) discharged by `exists_conformalFactor`,
for a push-in `ψ` with its flow representation (as produced by
`exists_pushIn_extension_of_smooth_flowRep`). -/
theorem exists_surfaceCGO_slice_of_flowRep [CompactSpace M]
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
    {C : SurfaceConductivityDensity c} (hC : C.IsScalarMultiple Ns s) :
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
      ∃ r : ℂ → F.SliceSpace X,
        (∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT (sliceRestr' F hX (F.cgoPotential S)) k
          (sliceRestr' F hX (F.ofFun aY) + r k)) ∧
        (∀ᶠ k in cobounded ℂ, ∀ i, ∀ z ∈ F.coreSlice X i,
          ρY k ((F.chart i).symm z) = sliceExt (r k) i z) := by
  obtain ⟨S, hS, hSpos, hSs⟩ := exists_conformalFactor hA hemb hrep hU Q hs hspos
  have hS' := fun j => hS _ (F.chart_mem_atlas j)
  exact ⟨S, hS', hSpos, hSs, exists_surfaceCGO_slice hA hψ hinj hint hbij hor N hU hQ hX hF hψX RS RT
    hΦ ha hNs hNN hs hspos hC hS' hSpos hSs⟩

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.SurfacePushIn.exists_surfaceCGO_slice_of_flowRep
