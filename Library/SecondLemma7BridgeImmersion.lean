import SecondLemma7BridgeTransfer
import ConformalMapSmoothnessPushIn

/-!
# Lemma 7 for surface 2: the transfer bridge for every smoothly immersed realization

`SecondLemma7TransferBridge` asks for the transfer data along SOME enlarged conformal realization
of `C₂`. The realization is chosen here: the push-in realization is a smooth immersion up to the
boundary (`smoothImmersionRealizationPremise`), so it suffices to give the transfer data along
EVERY smoothly immersed realization — a statement about the fixed geometry only.

* `SecondLemma7ImmersionTransfer` (residual) : for every smoothly immersed realization `R` of the
  interior conformal structure of `C₂` (`MY = range R.emb`): an open `N ⊇ MY`, a smooth `s > 0`
  over `N`, and for every smooth metric weight `G` positive near the core slices of `MY`
  constants `a, b ≥ 0` with the harmonic and solution transfers along `R.emb`.
* `secondLemma7TransferBridge_of_immersionTransfer`,
  `secondLemma7RealChartBound_of_immersionTransfer`.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

open HolChartFamily in
/-- **Residual hypothesis (transfer along every smoothly immersed realization of `C₂`).** For
the fixed charts, every smooth `C₂` and every `EnlargedConformalRealization` `R` of the interior
conformal structure of `C₂` whose embedding is a smooth immersion up to the boundary
(`MY = range R.emb`): an open `N ⊇ MY` and a smooth `s > 0` over `N`, such that for every metric
weight `G` (`WeightLaw`), smooth and positive on open sets `O i` containing the core slices of
`MY`, there are `a, b ≥ 0` with
* (harmonic transfer) every smooth `C₂`-harmonic `h` is `hg ∘ R.emb` with `hg` continuous on `MY`
  and harmonic chart readings over the cores of `interior MY`;
* (solution transfer) for every smooth real `C₂`-solution `v`: a real solution `u` of
  `div (s² ∇u) = 0` on the core slices of `MY`, smooth over `N`, and `Φ₀ ≥ 0` continuous on `MY`
  reading `|s u_z| G^{-1/2}` over the cores of `interior MY`, with `‖dv‖ ≤ a Φ₀ ∘ R.emb` on every
  closed chart core and `Φ₀ ∘ R.emb ≤ b ‖dv‖` at the inner face points.
(Expected: `s = (det C₂)^{1/4} ∘ R.emb⁻¹` and `u = v ∘ R.emb⁻¹`, both extended smoothly past
`MY`; `Φ₀ = s |du|_g` for `g = G |dz|²`; `a, b` from the smooth immersion and compactness.) -/
def SecondLemma7ImmersionTransfer (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c),
      ∀ R : EnlargedConformalRealization hA
          (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient), R.IsSmoothImmersion →
        ∃ N : Set R.Y, IsOpen N ∧ range R.emb ⊆ N ∧
        ∃ s : R.Y → ℝ, (∀ i, ContDiffOn ℝ ∞ (R.F.chartRead s i) (R.F.openSlice N i)) ∧
          (∀ p ∈ N, 0 < s p) ∧
        ∀ (G : R.κ → ℂ → ℝ) (O : R.κ → Set ℂ), WeightLaw R.F G → (∀ i, IsOpen (O i)) →
          (∀ i, R.F.coreSlice (range R.emb) i ⊆ O i) → (∀ i, ContDiffOn ℝ ∞ (G i) (O i)) →
          (∀ i, ∀ z ∈ O i, 0 < G i z) →
        ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        (∀ h : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → IsChartHarmonic c C₂ h →
          ∃ hg : R.Y → ℝ, (∀ x, hg (R.emb x) = h x) ∧ ContinuousOn hg (range R.emb) ∧
            HarmonicReading R.F (range R.emb) (fun i z => hg ((R.F.chart i).symm z))) ∧
        ∀ v : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v →
        (∀ k', ∀ q ∈ (c k').domain,
          chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector v (c k') x) q = 0) →
        ∃ u Φ₀ : R.Y → ℝ, ChartSmoothOn R.F N u ∧ ChartSqConductivityEq R.F (range R.emb) s u ∧
          ContinuousOn Φ₀ (range R.emb) ∧ (∀ p, 0 ≤ Φ₀ p) ∧
          (∀ i, ∀ z ∈ R.F.coreOpenSlice (interior (range R.emb)) i,
            Φ₀ ((R.F.chart i).symm z) = ‖R.F.conductivityFieldRaw s u i z‖ *
              Real.exp (-(1 / 2) * Real.log (G i z))) ∧
          (∀ k, ∀ q ∈ (c k).coordinateClosure,
            ‖surfaceChartCovector v (c k) q‖ ≤ a * Φ₀ (R.emb ((c k).coordinates.symm q))) ∧
          ∀ k y, InnerFacePoint c k y →
            Φ₀ (R.emb ((c k).coordinates.symm (chartProductCoordinates.symm (0, y)))) ≤
              b * ‖surfaceChartCovector v (c k) (chartProductCoordinates.symm (0, y))‖

/-- **`SecondLemma7TransferBridge` from the transfer along smoothly immersed realizations.** -/
theorem secondLemma7TransferBridge_of_immersionTransfer
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hB : SecondLemma7ImmersionTransfer c) : SecondLemma7TransferBridge c := by
  intro hA hcover hbd C₂ h₂
  obtain ⟨R, hE⟩ := smoothImmersionRealizationPremise hA hcover hbd C₂ h₂
  exact ⟨R, hB hA hcover hbd C₂ h₂ R hE⟩

/-- **`SecondLemma7RealChartBound` from the transfer along smoothly immersed realizations.** -/
theorem secondLemma7RealChartBound_of_immersionTransfer
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hB : SecondLemma7ImmersionTransfer c) : SecondLemma7RealChartBound c :=
  secondLemma7RealChartBound_of_transferBridge
    (secondLemma7TransferBridge_of_immersionTransfer hB)

end PLaplaceGenus

#print axioms PLaplaceGenus.secondLemma7TransferBridge_of_immersionTransfer
#print axioms PLaplaceGenus.secondLemma7RealChartBound_of_immersionTransfer
