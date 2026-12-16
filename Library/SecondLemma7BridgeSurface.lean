import WeightedSecondAssembly

/-!
# Lemma 7 for a single real solution on a Riemann surface, with a uniform constant

`exists_weighted_bound_real_solution` : for the fixed surface data of
`second_solution_weighted_bound_of_solutions` (a finite holomorphic chart family covering compact
`K` and `X`, the right inverse `R` of `∂̄`, a metric weight `G`, readings `m`, a positive smooth
`s` over an open `N ⊇ X`) there is `E > 0` such that for every `τ ∈ ℝ`, every harmonic reading
`h`, every real solution `u` of `div (s² ∇u) = 0` smooth over `N` and every weighted reading
`Φ = |s u_z| e^{m - τh}` of it: `Φ ≤ S` on the frontier of `M` implies `Φ ≤ E S` on `M`.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

namespace ParametrixData

namespace FiniteRankCorrection

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}
  [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [ConnectedSpace Y]
  [Fintype ι] {X : Set Y} {D : F.ParametrixData X}

/-- **Lemma 7 for one real solution, uniform constant.** -/
theorem exists_weighted_bound_real_solution (R : D.FiniteRankCorrection)
    {K Ω M N : Set Y} (hK : IsCompact K) (hKc : (Kᶜ).Nonempty) (hFK : F.covers K)
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K) (hΩc : IsPreconnected Ω) (hMΩ : M ⊆ Ω)
    (hM' : (Ω \ M).Nonempty)
    (hX : IsCompact X) (hF : F.covers X) (hM : IsCompact M) (hMne : M.Nonempty)
    (hfr : (frontier M).Nonempty) (hMX : M ⊆ X) (hN : IsOpen N) (hXN : X ⊆ N)
    {G : ι → ℂ → ℝ} (hGlaw : WeightLaw F G) (hGc : ∀ i, ContinuousOn (G i) (F.coreSlice X i))
    (hGs : ∀ i, ContDiffOn ℝ 1 (G i) (F.interiorSlice X i))
    (hG0 : ∀ i, ∀ z ∈ F.coreSlice X i, 0 < G i z)
    (hG0' : ∀ i, ∀ z ∈ F.interiorSlice X i, 0 < G i z)
    {m : ι → ℂ → ℝ} {Om : ι → Set ℂ} (hOm : ∀ i, IsOpen (Om i))
    (hMOm : ∀ i, F.coreSlice M i ⊆ Om i) (hm : ∀ i, ContDiffOn ℝ 2 (m i) (Om i))
    {s : Y → ℝ} (hs : ∀ i, ContDiffOn ℝ ∞ (F.chartRead s i) (F.openSlice N i))
    (hs0 : ∀ p ∈ N, 0 < s p) :
    ∃ E : ℝ, 0 < E ∧ ∀ (τ : ℝ) (h : ι → ℂ → ℝ) (u : Y → ℝ) (Φ : Y → ℝ),
      HarmonicReading F M h → ChartSmoothOn F N u → ChartSqConductivityEq F X s u →
      WeightedReading F M s u m h τ Φ →
      ∀ S, (∀ q ∈ frontier M, Φ q ≤ S) → ∀ p ∈ M, Φ p ≤ E * S := by
  have hρ : ChartSubharmonicFamily F M :=
    chartSubharmonicFamily_of_simpleZeros hK hKc hFK hΩ hΩK hΩc hMΩ hM' hM
  obtain ⟨c, hc, hsc⟩ := exists_conductivity_constant hX hN hXN hs hs0
  obtain ⟨E, hE, hb⟩ := R.exists_weighted_bound_real hX hF hM hMne hfr hMX hGlaw hGc hGs
    hG0 hG0' hOm hMOm hm hρ hc
  refine ⟨E, hE, fun τ h u Φ hh hu he ⟨hΦc, hΦ0, hΦr⟩ S hS => ?_⟩
  exact hb τ h Φ hh (realComponentData_of_solution hN hXN hMX hu hs hs0 hsc he hΦc hΦ0 hΦr) S hS

end FiniteRankCorrection

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_weighted_bound_real_solution
