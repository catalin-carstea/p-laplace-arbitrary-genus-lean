import SecondLemma7Bridge
import ConformalRecoveryAssemblyRealization

/-!
# Lemma 7 for surface 2: the surface bridge from an enlarged conformal realization

The fixed Lemma 7 set-up of `SecondLemma7SurfaceBridge` (the Riemann surface `Y`, the finite chart
family, the compact `K ⊇ Ω ⊇ MY`, `X = MY` with `Xᶜ ≠ ∅` covered by the charts, `MY` and its
frontier nonempty, the map `ψ` with the frontier of `MY` only over `∂M`) is read off an
`EnlargedConformalRealization` of the interior conformal structure of `C₂` (`Y`, `F`, `K`, `Ω`,
`emb`, `GermSetting K Ω (range emb)`, `mem_interior_iff`). Such realizations exist
(`enlargedRealizationPremise'`).

* `SecondLemma7RealizationBridge` (residual) : for some realization `R` of `C₂`: an open
  `N ⊇ range R.emb`, a metric weight `G`, `C²` readings `m`, a smooth `s > 0`, comparison
  constants `a, b ≥ 0`, and the harmonic and solution transfers along `R.emb` (as in
  `SecondLemma7SurfaceBridge` with `X = MY = range R.emb`, `ψ = R.emb`).
* `secondLemma7SurfaceBridge_of_realizationBridge` : `SecondLemma7SurfaceBridge c` from it.
* `secondLemma7RealChartBound_of_realizationBridge` : `SecondLemma7RealChartBound c` from it.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

open HolChartFamily in
/-- **Residual hypothesis (the transfer data on an enlarged conformal realization of `C₂`).**
For the fixed charts and every smooth `C₂` there is an `EnlargedConformalRealization` `R` of the
interior conformal structure of `C₂` (with `MY = range R.emb`) and
* an open `N ⊇ MY`, a metric weight `G` (continuous, positive, `C¹` inside) on the core slices
  of `MY`, `C²` readings `m` near the core slices of `MY`, a smooth `s > 0` over `N`;
* constants `a, b ≥ 0`;
* (harmonic transfer) every smooth `C₂`-harmonic `h` is `hg ∘ R.emb` with `hg` continuous on `MY`
  and harmonic chart readings over the cores of `interior MY`;
* (solution transfer) for every smooth real `C₂`-solution `v`: a real solution `u` of
  `div (s² ∇u) = 0` on the core slices of `MY`, smooth over `N`, and its unweighted reading
  `Φ₀ ≥ 0` (continuous on `MY`, reading `|s u_z| e^{m}` over the cores of `interior MY`) with
  `‖dv‖ ≤ a Φ₀ ∘ R.emb` on every closed chart core and `Φ₀ ∘ R.emb ≤ b ‖dv‖` at the inner face
  points.
(Expected: `Φ₀ = s |du|_g` for the conformal metric `g` with weight `G`, `m = log |dz|_g`,
`u` a smooth extension past `MY` of `v ∘ R.emb⁻¹`, `s = (det C₂)^{1/4} ∘ R.emb⁻¹` extended.) -/
def SecondLemma7RealizationBridge (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c),
      ∃ R : EnlargedConformalRealization hA
          (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient),
        ∃ N : Set R.Y, IsOpen N ∧ range R.emb ⊆ N ∧
        ∃ (G : R.κ → ℂ → ℝ), WeightLaw R.F G ∧
          (∀ i, ContinuousOn (G i) (R.F.coreSlice (range R.emb) i)) ∧
          (∀ i, ContDiffOn ℝ 1 (G i) (R.F.interiorSlice (range R.emb) i)) ∧
          (∀ i, ∀ z ∈ R.F.coreSlice (range R.emb) i, 0 < G i z) ∧
          (∀ i, ∀ z ∈ R.F.interiorSlice (range R.emb) i, 0 < G i z) ∧
        ∃ (m : R.κ → ℂ → ℝ) (Om : R.κ → Set ℂ), (∀ i, IsOpen (Om i)) ∧
          (∀ i, R.F.coreSlice (range R.emb) i ⊆ Om i) ∧ (∀ i, ContDiffOn ℝ 2 (m i) (Om i)) ∧
        ∃ s : R.Y → ℝ, (∀ i, ContDiffOn ℝ ∞ (R.F.chartRead s i) (R.F.openSlice N i)) ∧
          (∀ p ∈ N, 0 < s p) ∧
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
            Φ₀ ((R.F.chart i).symm z) = ‖R.F.conductivityFieldRaw s u i z‖ * Real.exp (m i z)) ∧
          (∀ k, ∀ q ∈ (c k).coordinateClosure,
            ‖surfaceChartCovector v (c k) q‖ ≤ a * Φ₀ (R.emb ((c k).coordinates.symm q))) ∧
          ∀ k y, InnerFacePoint c k y →
            Φ₀ (R.emb ((c k).coordinates.symm (chartProductCoordinates.symm (0, y)))) ≤
              b * ‖surfaceChartCovector v (c k) (chartProductCoordinates.symm (0, y))‖

/-- **`SecondLemma7SurfaceBridge` from the realization bridge.** -/
theorem secondLemma7SurfaceBridge_of_realizationBridge {c : ι → RelativelyCompactSurfaceChart M}
    [Fintype ι] [CompactSpace M] [ConnectedSpace M] (hB : SecondLemma7RealizationBridge c) :
    SecondLemma7SurfaceBridge c := by
  intro hA hcover hbd C₂ h₂
  obtain ⟨R, N, hN, hXN, G, hGlaw, hGc, hGs, hG0, hG0', m, Om, hOm, hMOm, hm, s, hs, hs0,
    a, b, ha, hb, hharm, hsol⟩ := hB hA hcover hbd C₂ h₂
  have S := R.setting
  set MY := range R.emb with hMYdef
  have hMYc : IsClosed MY := S.hMc.isClosed
  -- frontier points of `MY` are images of boundary points
  have hfr : ∀ p ∈ frontier MY, ∃ x ∈ (𝓡∂ 2).boundary M, R.emb x = p := by
    intro p hp
    obtain ⟨x, rfl⟩ : p ∈ MY := hMYc.frontier_subset hp
    refine ⟨x, ?_, rfl⟩
    rw [← (𝓡∂ 2).compl_interior]
    intro hx
    exact hp.2 ((R.mem_interior_iff x).1 hx)
  obtain ⟨x₀, hx₀⟩ := hbd
  have hx₀' : x₀ ∉ (𝓡∂ 2).interior M := by
    rw [← (𝓡∂ 2).compl_interior] at hx₀; exact hx₀
  have hfrne : (frontier MY).Nonempty :=
    ⟨R.emb x₀, subset_closure (mem_range_self x₀),
      fun h => hx₀' ((R.mem_interior_iff x₀).2 h)⟩
  obtain ⟨p₀, hp₀Ω, hp₀M⟩ := S.hM
  refine ⟨R.Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, R.κ, inferInstance, R.F, R.K, R.Ω, MY, MY, N, S.hK, S.hKc, S.hF, S.hΩ, S.hΩK,
    S.hΩc, S.hMΩ, S.hM, S.hMc, ⟨p₀, hp₀M⟩,
    fun p hp => S.hF (interior_subset (S.hΩK (S.hMΩ hp))), S.hMc, ⟨R.emb x₀, mem_range_self x₀⟩,
    hfrne, subset_rfl, hN, hXN, G, hGlaw, hGc, hGs, hG0, hG0', m, Om, hOm, hMOm, hm, s, hs, hs0,
    R.emb, mem_range_self, hfr, a, b, ha, hb, hharm, hsol⟩

/-- **`SecondLemma7RealChartBound` from the realization bridge.** -/
theorem secondLemma7RealChartBound_of_realizationBridge
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hB : SecondLemma7RealizationBridge c) : SecondLemma7RealChartBound c :=
  secondLemma7RealChartBound_of_surfaceBridge (secondLemma7SurfaceBridge_of_realizationBridge hB)

end PLaplaceGenus

#print axioms PLaplaceGenus.secondLemma7SurfaceBridge_of_realizationBridge
#print axioms PLaplaceGenus.secondLemma7RealChartBound_of_realizationBridge
