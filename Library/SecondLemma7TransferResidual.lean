import SecondLemma7TransferEquation

/-!
# Lemma 7 for surface 2: the remaining transfer residuals, split

`SecondLemma7SolutionTransferExt` is split into two independent residuals about a fixed smoothly
immersed realization `R` (`MY = range R.emb`):

* `SecondLemma7ExtensionPremise` (residual) : an open `N ⊇ MY` and `s > 0` smooth over `N`
  extending `(det C₂)^{1/4}`, such that every smooth `v : M → ℝ` has an extension `u` smooth over
  `N` (`u ∘ R.emb = v`).
* `SecondLemma7ComparisonPremise` (residual) : for every open `N ⊇ MY`, every `s > 0` smooth over
  `N` and every metric weight `G`, comparison functions `θ k, θ' k` continuous on the closed chart
  cores such that for every smooth `v : M → ℝ` and every extension `u` of `v` smooth over `N`:
  `‖dv‖ ≤ θ k · |s du|_g ∘ R.emb` on the closed chart cores and `|s du|_g ∘ R.emb ≤ θ' k ‖dv‖` at
  the inner face points.
* `secondLemma7SolutionTransferExt_of_premises`.
* `secondLemma7ImmersionTransfer_of_premises`, `secondLemma7ChartPremise_of_premises` : the
  deliverables from the two premises.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

open HolChartFamily in
/-- **Residual hypothesis (smooth extension past `MY`).** For every smoothly immersed realization
`R` of the interior conformal structure of `C₂`: an open `N ⊇ MY` and `s > 0` smooth over `N` with
`s ∘ R.emb ∘ coords⁻¹ = (det C₂)^{1/4}` on the chart domains, such that every smooth `v : M → ℝ`
extends to `u : Y → ℝ` smooth over `N` (`u ∘ R.emb = v`). (Expected: Seeley extension in the
chart readings of `R.emb`, which are smooth immersions up to the boundary, glued by a partition
of unity on `Y`.) -/
def SecondLemma7ExtensionPremise (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c),
      ∀ R : EnlargedConformalRealization hA
          (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient), R.IsSmoothImmersion →
        ∃ N : Set R.Y, IsOpen N ∧ range R.emb ⊆ N ∧
        ∃ s : R.Y → ℝ, (∀ i, ContDiffOn ℝ ∞ (R.F.chartRead s i) (R.F.openSlice N i)) ∧
          (∀ p ∈ N, 0 < s p) ∧
          (∀ k, ∀ q ∈ (c k).domain,
            s (R.emb ((c k).coordinates.symm q)) = √(√(C₂.coeff k q).det)) ∧
        ∀ v : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v →
          ∃ u : R.Y → ℝ, ChartSmoothOn R.F N u ∧ ∀ x, u (R.emb x) = v x

open HolChartFamily in
/-- **Residual hypothesis (comparison of `|dv|` with `|s du|_g`).** For every smoothly immersed
realization `R`, every open `N ⊇ MY`, every `s > 0` smooth over `N` and every metric weight `G`
(smooth and positive near the core slices of `MY`) there are comparison functions `θ k, θ' k`,
continuous on the closed chart cores, such that for every smooth `v : M → ℝ` and every extension
`u` of `v` smooth over `N`: `‖dv‖ ≤ θ k · |s du|_g ∘ R.emb` on the closed chart cores and
`|s du|_g ∘ R.emb ≤ θ' k · ‖dv‖` at the inner face points. (Expected: `dv = du ∘ D(R.emb)` up to
the boundary, the immersion is invertible, and `‖D(R.emb)‖_g`, `‖D(R.emb)⁻¹‖_g` are continuous.) -/
def SecondLemma7ComparisonPremise (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c),
      ∀ R : EnlargedConformalRealization hA
          (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient), R.IsSmoothImmersion →
        ∀ N : Set R.Y, IsOpen N → range R.emb ⊆ N →
        ∀ s : R.Y → ℝ, (∀ i, ContDiffOn ℝ ∞ (R.F.chartRead s i) (R.F.openSlice N i)) →
          (∀ p ∈ N, 0 < s p) →
        ∀ (G : R.κ → ℂ → ℝ) (O : R.κ → Set ℂ), WeightLaw R.F G → (∀ i, IsOpen (O i)) →
          (∀ i, R.F.coreSlice (range R.emb) i ⊆ O i) → (∀ i, ContDiffOn ℝ ∞ (G i) (O i)) →
          (∀ i, ∀ z ∈ O i, 0 < G i z) →
        ∃ θ θ' : ι → EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ k, ContinuousOn (θ k) (c k).coordinateClosure) ∧
          (∀ k, ContinuousOn (θ' k) (c k).coordinateClosure) ∧
        ∀ v : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v →
        ∀ u : R.Y → ℝ, ChartSmoothOn R.F N u → (∀ x, u (R.emb x) = v x) →
          (∀ k, ∀ q ∈ (c k).coordinateClosure,
            ‖surfaceChartCovector v (c k) q‖ ≤
              θ k q * R.F.weightedFieldNorm s u G (R.emb ((c k).coordinates.symm q))) ∧
          ∀ k y, InnerFacePoint c k y →
            R.F.weightedFieldNorm s u G
                (R.emb ((c k).coordinates.symm (chartProductCoordinates.symm (0, y)))) ≤
              θ' k (chartProductCoordinates.symm (0, y)) *
                ‖surfaceChartCovector v (c k) (chartProductCoordinates.symm (0, y))‖

/-- **The solution transfer (extension and comparison) from the two premises.** -/
theorem secondLemma7SolutionTransferExt_of_premises {c : ι → RelativelyCompactSurfaceChart M}
    [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hX : SecondLemma7ExtensionPremise c) (hC : SecondLemma7ComparisonPremise c) :
    SecondLemma7SolutionTransferExt c := by
  intro hA hcover hbd C₂ h₂ R hE
  obtain ⟨N, hN, hMN, s, hs, hs0, hsk, hext⟩ := hX hA hcover hbd C₂ h₂ R hE
  refine ⟨N, hN, hMN, s, hs, hs0, hsk, fun G O hG hO hMO hGs hG0 => ?_⟩
  obtain ⟨θ, θ', hθ, hθ', hcmp⟩ := hC hA hcover hbd C₂ h₂ R hE N hN hMN s hs hs0 G O hG hO hMO
    hGs hG0
  refine ⟨θ, θ', hθ, hθ', fun v hv _ => ?_⟩
  obtain ⟨u, hu, huv⟩ := hext v hv
  exact ⟨u, hu, huv, hcmp v hv u hu huv⟩

/-- **`SecondLemma7ImmersionTransfer` from the extension and comparison premises.** -/
theorem secondLemma7ImmersionTransfer_of_premises {c : ι → RelativelyCompactSurfaceChart M}
    [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hX : SecondLemma7ExtensionPremise c) (hC : SecondLemma7ComparisonPremise c) :
    SecondLemma7ImmersionTransfer c :=
  secondLemma7ImmersionTransfer_of_ext (secondLemma7SolutionTransferExt_of_premises hX hC)

/-- **`SecondLemma7ChartPremise` from the extension and comparison premises.** -/
theorem secondLemma7ChartPremise_of_premises {c : ι → RelativelyCompactSurfaceChart M}
    [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hX : SecondLemma7ExtensionPremise c) (hC : SecondLemma7ComparisonPremise c) :
    SecondLemma7ChartPremise c :=
  secondLemma7ChartPremise_of_ext (secondLemma7SolutionTransferExt_of_premises hX hC)

end PLaplaceGenus

#print axioms PLaplaceGenus.secondLemma7SolutionTransferExt_of_premises
#print axioms PLaplaceGenus.secondLemma7ImmersionTransfer_of_premises
#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_premises
