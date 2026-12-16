import SecondLemma7BridgeRealization
import SecondLemma7BridgeMetric

/-!
# Lemma 7 for surface 2: the realization bridge from the transfer along the realization

The metric weight `G` and the readings `m` of `SecondLemma7RealizationBridge` are constructed
here: from the `GermSetting` of the realization, finitely many functions holomorphic near
`MY = range R.emb` with no common critical point on `MY` (`chartSubharmonicFamily_of_simpleZeros`)
give the smooth positive weight `G = ∑ |g_l'|²` (`exists_metricWeight`, with smoothness and
positivity on the interior slices from the law, `metricWeight_interiorSlice`) and
`m = -(1/2) log G` (`= log |dz|_g` for the metric `g = G |dz|²`).

* `SecondLemma7TransferBridge` (residual) : for some realization `R` of `C₂`: an open `N ⊇ MY` and
  a smooth `s > 0` over `N` such that for **every** smooth metric weight `G` positive near the core
  slices of `MY` there are constants `a, b ≥ 0` and the harmonic and solution transfers along
  `R.emb`, the reading of `Φ₀` taken with `m = -(1/2) log G`.
* `secondLemma7RealizationBridge_of_transferBridge`,
  `secondLemma7RealChartBound_of_transferBridge`.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

open HolChartFamily in
/-- **Residual hypothesis (transfer along an enlarged conformal realization of `C₂`).** For the
fixed charts and every smooth `C₂`: an `EnlargedConformalRealization` `R` of the interior conformal
structure of `C₂` (`MY = range R.emb`), an open `N ⊇ MY` and a smooth `s > 0` over `N`, such that
for every metric weight `G` (`WeightLaw`), smooth and positive on open sets `O i` containing the
core slices of `MY`, there are `a, b ≥ 0` with
* (harmonic transfer) every smooth `C₂`-harmonic `h` is `hg ∘ R.emb` with `hg` continuous on `MY`
  and harmonic chart readings over the cores of `interior MY`;
* (solution transfer) for every smooth real `C₂`-solution `v`: a real solution `u` of
  `div (s² ∇u) = 0` on the core slices of `MY`, smooth over `N`, and `Φ₀ ≥ 0` continuous on `MY`
  reading `|s u_z| G^{-1/2}` over the cores of `interior MY`, with `‖dv‖ ≤ a Φ₀ ∘ R.emb` on every
  closed chart core and `Φ₀ ∘ R.emb ≤ b ‖dv‖` at the inner face points.
(Expected: `s = (det C₂)^{1/4} ∘ R.emb⁻¹`, `u` = `v ∘ R.emb⁻¹` extended smoothly past `MY`,
`Φ₀ = s |du|_g`; the constants from the smoothness of `R.emb` up to `∂M` and compactness.) -/
def SecondLemma7TransferBridge (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c),
      ∃ R : EnlargedConformalRealization hA
          (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient),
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

open HolChartFamily in
/-- **`SecondLemma7RealizationBridge` from the transfer bridge** (constructing `G`, `m`). -/
theorem secondLemma7RealizationBridge_of_transferBridge
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hB : SecondLemma7TransferBridge c) : SecondLemma7RealizationBridge c := by
  intro hA hcover hbd C₂ h₂
  obtain ⟨R, N, hN, hXN, s, hs, hs0, htr⟩ := hB hA hcover hbd C₂ h₂
  have S := R.setting
  have hρ : ChartSubharmonicFamily R.F (range R.emb) :=
    chartSubharmonicFamily_of_simpleZeros S.hK S.hKc S.hF S.hΩ S.hΩK S.hΩc S.hMΩ S.hM S.hMc
  have hcov : R.F.covers (range R.emb) := fun p hp => S.hF (interior_subset (S.hΩK (S.hMΩ hp)))
  obtain ⟨G, O, hG, hO, hXO, hGs, hG0⟩ := exists_metricWeight hρ
  have hint := fun i => metricWeight_interiorSlice hG hO hXO hGs hG0 hcov i
  obtain ⟨a, b, ha, hb, hharm, hsol⟩ := htr G O hG hO hXO hGs hG0
  refine ⟨R, N, hN, hXN, G, hG, fun i => (hGs i).continuousOn.mono (hXO i),
    fun i z hz => ((hint i z hz).1.of_le (by simp)).contDiffWithinAt,
    fun i z hz => hG0 i z (hXO i hz), fun i z hz => (hint i z hz).2,
    fun i z => -(1 / 2) * Real.log (G i z), O, hO, hXO, fun i => ?_, s, hs, hs0, a, b, ha, hb,
    hharm, hsol⟩
  exact (contDiffOn_const.mul ((hGs i).log fun z hz => (hG0 i z hz).ne')).of_le (by simp)

/-- **`SecondLemma7RealChartBound` from the transfer bridge.** -/
theorem secondLemma7RealChartBound_of_transferBridge
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hB : SecondLemma7TransferBridge c) : SecondLemma7RealChartBound c :=
  secondLemma7RealChartBound_of_realizationBridge
    (secondLemma7RealizationBridge_of_transferBridge hB)

end PLaplaceGenus

#print axioms PLaplaceGenus.secondLemma7RealizationBridge_of_transferBridge
#print axioms PLaplaceGenus.secondLemma7RealChartBound_of_transferBridge
