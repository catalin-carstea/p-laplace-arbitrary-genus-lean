import WeightedSecondRhoGlobal

/-!
# The weighted bound for the second solution: assembly

`second_solution_weighted_bound_of_solutions` combines
* step (i) `chartSubharmonicFamily_of_simpleZeros` (Lemma 4 + compactness),
* step (ii) `realComponentData_of_solution` for the real and imaginary parts `u₁, u₂` of `v₂`
  (with the constant `c` of `exists_conductivity_constant`),
* Lemma 7 (`exists_weighted_bound_complex`, core-local form),
* step (iii) the boundary estimate `SecondBoundaryBound` (an input),

into `SecondSolutionWeightedBound M Φ`: `Φ ε t ≤ C₀ t` on `M` for large `t`, `ε = ±1`, where
`Φ ε t` is (dominated by the sum of, and dominates each of) the Lemma 7 quantities
`|s ∂u_k| e^{m - εt h}` of the two real components.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate Laplacian

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

/-- The conductivity equation `s Δu + 2 ∇s · ∇u = 0` (`div (s² ∇u) = 0`) for a real function in
the charts, on the core slices of `X`. -/
def ChartSqConductivityEq (F : HolChartFamily Y ι) (X : Set Y) (s u : Y → ℝ) : Prop :=
  ∀ i, ∀ z ∈ F.coreSlice X i,
    (F.chartRead s i z : ℂ) * Δ (fun w => (F.chartRead u i w : ℂ)) z +
      2 * ((fderiv ℝ (F.chartRead s i) z 1 : ℂ) *
          fderiv ℝ (fun w => (F.chartRead u i w : ℂ)) z 1 +
        (fderiv ℝ (F.chartRead s i) z I : ℂ) *
          fderiv ℝ (fun w => (F.chartRead u i w : ℂ)) z I) = 0

/-- `u` is smooth in every chart over `N`. -/
def ChartSmoothOn (F : HolChartFamily Y ι) (N : Set Y) (u : Y → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (fun z => (F.chartRead u i z : ℂ)) (F.openSlice N i)

/-- `Φ ≥ 0` is continuous on `M` and reads `|s u_z| e^{m - τ h}` in the charts over
`interior M`. -/
def WeightedReading (F : HolChartFamily Y ι) (M : Set Y) (s u : Y → ℝ) (m h : ι → ℂ → ℝ)
    (τ : ℝ) (Φ : Y → ℝ) : Prop :=
  ContinuousOn Φ M ∧ (∀ p, 0 ≤ Φ p) ∧ ∀ i, ∀ z ∈ F.coreOpenSlice (interior M) i,
    Φ ((F.chart i).symm z) = ‖F.conductivityFieldRaw s u i z‖ * Real.exp (m i z - τ * h i z)

namespace ParametrixData

namespace FiniteRankCorrection

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [ConnectedSpace Y]
  [Fintype ι] {X : Set Y} {D : F.ParametrixData X}

/-- **The weighted bound for the second solution (Lemma 9 via Lemma 7), assembled.**

Fixed data: `F` covers a compact `K` (`Kᶜ ≠ ∅`) and the compact `X`; `M` is compact with nonempty
frontier, `M ⊆ X ⊆ N` (`N` open), `M` inside a preconnected open `Ω ⊆ interior K` with
`Ω \ M ≠ ∅`; `R` is the right inverse of `∂̄` on `X` (Lemma 3); `G` a metric weight; `m` the
readings of `log |dz|_g`, `C²` near the core slices of `M`; `h` a harmonic reading; `s > 0` smooth
over `N`.

Per `ε = ±1` and large `t`: the real and imaginary parts `u₁ ε t`, `u₂ ε t` of `v₂` are smooth
over `N`, solve `div (s² ∇u) = 0` on the core slices of `X`, and `Φ₁ ε t`, `Φ₂ ε t` are their
weighted readings with `τ = εt`, with `Φ ≤ Φ₁ + Φ₂` and `Φ_k ≤ Φ`.

Then the boundary estimate `SecondBoundaryBound M Φ` implies `SecondSolutionWeightedBound M Φ`. -/
theorem second_solution_weighted_bound_of_solutions (R : D.FiniteRankCorrection)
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
    {h : ι → ℂ → ℝ} (hh : HarmonicReading F M h)
    {s : Y → ℝ} (hs : ∀ i, ContDiffOn ℝ ∞ (F.chartRead s i) (F.openSlice N i))
    (hs0 : ∀ p ∈ N, 0 < s p)
    {u₁ u₂ : ℝ → ℝ → Y → ℝ} {Φ Φ₁ Φ₂ : ℝ → ℝ → Y → ℝ}
    (hsol : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop,
      ChartSmoothOn F N (u₁ ε t) ∧ ChartSmoothOn F N (u₂ ε t) ∧
      ChartSqConductivityEq F X s (u₁ ε t) ∧ ChartSqConductivityEq F X s (u₂ ε t) ∧
      WeightedReading F M s (u₁ ε t) m h (ε * t) (Φ₁ ε t) ∧
      WeightedReading F M s (u₂ ε t) m h (ε * t) (Φ₂ ε t) ∧
      (∀ p, Φ ε t p ≤ Φ₁ ε t p + Φ₂ ε t p) ∧ (∀ p, Φ₁ ε t p ≤ Φ ε t p) ∧
      (∀ p, Φ₂ ε t p ≤ Φ ε t p))
    (hbd : SecondBoundaryBound M Φ) :
    SecondSolutionWeightedBound M Φ := by
  have hρ : ChartSubharmonicFamily F M :=
    chartSubharmonicFamily_of_simpleZeros hK hKc hFK hΩ hΩK hΩc hMΩ hM' hM
  obtain ⟨c, hc, hsc⟩ := exists_conductivity_constant hX hN hXN hs hs0
  refine R.second_solution_weighted_bound hX hF hM hMne hfr hMX hGlaw hGc hGs hG0 hG0' hOm
    hMOm hm hρ hc hh (Φ₁ := Φ₁) (Φ₂ := Φ₂) (fun ε hε => ?_) hbd
  filter_upwards [hsol ε hε] with t ⟨hu₁, hu₂, he₁, he₂, ⟨hc₁, h0₁, hr₁⟩, ⟨hc₂, h0₂, hr₂⟩,
    hsum, hle₁, hle₂⟩
  exact ⟨realComponentData_of_solution hN hXN hMX hu₁ hs hs0 hsc he₁ hc₁ h0₁ hr₁,
    realComponentData_of_solution hN hXN hMX hu₂ hs hs0 hsc he₂ hc₂ h0₂ hr₂, hsum, hle₁, hle₂⟩

end FiniteRankCorrection

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.second_solution_weighted_bound_of_solutions
