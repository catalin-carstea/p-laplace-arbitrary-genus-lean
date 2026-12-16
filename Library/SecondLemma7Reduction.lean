import HolomorphicTraceLinkedAssembly

/-!
# Lemma 7 for surface 2: reduction of the chart premise to the real weighted bound

`SecondLemma7ChartPremise` (in `HolomorphicTraceLinkedAssembly`) asks, for families `u₂, w₂` of
smooth `C₂`-solutions and a fixed smooth `C₂`-harmonic `g`, that the weighted face bound
`e^{-εtg} (‖du₂‖ + ‖dw₂‖) ≤ c₀ t` on the inner faces implies the weighted interior bound
`≤ C₀ t` on the closed chart cores.

Here this is reduced to Lemma 7 of the manuscript (`weightineq`, lines 182–212) exactly in the
form stated there: for a *single* real smooth conductivity solution `v`, any smooth harmonic `h`
and any `τ ∈ ℝ`,
`sup_M e^{-τh} |dv| ≤ E · sup_{∂M} e^{-τh} |dv|`,
with `E` depending only on the fixed surface data (charts and `C₂`), *not* on `h`, `τ`, `v`;
the boundary supremum is read on the inner chart faces (which cover `∂M`) and both sides in the
fixed half-space charts.

* `SecondLemma7RealChartBound` (residual) : the real, single-solution chart form of Lemma 7
  for surface 2 (fixed geometric data of surface 2 only).
* `secondLemma7ChartPremise_of_realChartBound` : `SecondLemma7ChartPremise c` from it
  (apply it with `τ = εt` to `u₂ ε t` and `w₂ ε t` separately and add).
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- **Residual hypothesis (Lemma 7 for surface 2, real chart form).** For the fixed charts and
every smooth conductivity `C₂` there is a constant `E ≥ 0` such that for every smooth
`C₂`-harmonic `h`, every `τ ∈ ℝ` and every smooth real `C₂`-solution `v` on `M`
(chart divergence `div (C₂ ∇v) = 0` in all charts) and every `S`:
if `e^{-τh} ‖dv‖ ≤ S` at all inner face points, then `e^{-τh} ‖dv‖ ≤ E S` on every closed chart
core. This is `weightineq` of Lemma 7 for real `v` read in the fixed half-space charts; the
constant depends only on the fixed data of surface 2 (`c`, `C₂`), not on `h, τ, v`. -/
def SecondLemma7RealChartBound (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (_hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c), C₂.IsSmooth c →
      ∃ E₀ : ℝ, 0 ≤ E₀ ∧
        ∀ h : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → IsChartHarmonic c C₂ h →
        ∀ τ : ℝ, ∀ v : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v →
        (∀ k', ∀ q ∈ (c k').domain,
          chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector v (c k') x) q = 0) →
        ∀ S : ℝ,
          (∀ k y, InnerFacePoint c k y →
            Real.exp (-(τ * h ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))))) *
              ‖surfaceChartCovector v (c k) (chartProductCoordinates.symm (0, y))‖ ≤ S) →
          ∀ k, ∀ q ∈ (c k).coordinateClosure,
            Real.exp (-(τ * h ((c k).coordinates.symm q))) *
              ‖surfaceChartCovector v (c k) q‖ ≤ E₀ * S

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- **`SecondLemma7ChartPremise` from the real chart form of Lemma 7.** -/
theorem secondLemma7ChartPremise_of_realChartBound {c : ι → RelativelyCompactSurfaceChart M}
    [Fintype ι] [CompactSpace M] [ConnectedSpace M] (hL : SecondLemma7RealChartBound c) :
    SecondLemma7ChartPremise c := by
  intro hA hcover hbd C₂ h₂ g hg hgh u₂ w₂ hu hw hdu hdw c₀ hface
  obtain ⟨E₀, hE₀, hE⟩ := hL hA hcover hbd C₂ h₂
  refine ⟨2 * E₀ * c₀, fun ε hε => ?_⟩
  filter_upwards [hface ε hε] with t ht k q hq
  have hwt : ∀ k y, 0 ≤ linkedFaceWeight c g ε t k y := fun k y => linkedFaceWeight_nonneg c g ε t k y
  -- the face bounds for `u₂` and `w₂` separately
  have hfu : ∀ k y, InnerFacePoint c k y →
      Real.exp (-((ε * t) * g ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))))) *
        ‖surfaceChartCovector (u₂ ε t) (c k) (chartProductCoordinates.symm (0, y))‖ ≤ c₀ * t := by
    intro k y hky
    have h1 := ht k y hky
    have h0 := hwt k y
    simp only [weightedFaceCovector] at h1
    change linkedFaceWeight c g ε t k y *
      ‖surfaceChartCovector (u₂ ε t) (c k) (chartProductCoordinates.symm (0, y))‖ ≤ c₀ * t
    nlinarith [norm_nonneg (surfaceChartCovector (w₂ ε t) (c k) (chartProductCoordinates.symm (0, y)))]
  have hfw : ∀ k y, InnerFacePoint c k y →
      Real.exp (-((ε * t) * g ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))))) *
        ‖surfaceChartCovector (w₂ ε t) (c k) (chartProductCoordinates.symm (0, y))‖ ≤ c₀ * t := by
    intro k y hky
    have h1 := ht k y hky
    have h0 := hwt k y
    simp only [weightedFaceCovector] at h1
    change linkedFaceWeight c g ε t k y *
      ‖surfaceChartCovector (w₂ ε t) (c k) (chartProductCoordinates.symm (0, y))‖ ≤ c₀ * t
    nlinarith [norm_nonneg (surfaceChartCovector (u₂ ε t) (c k) (chartProductCoordinates.symm (0, y)))]
  have iu := hE g hg hgh (ε * t) (u₂ ε t) (hu ε t) (hdu ε t) (c₀ * t) hfu k q hq
  have iw := hE g hg hgh (ε * t) (w₂ ε t) (hw ε t) (hdw ε t) (c₀ * t) hfw k q hq
  simp only [chartWeightedCovector]
  nlinarith

end PLaplaceGenus

#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_realChartBound
