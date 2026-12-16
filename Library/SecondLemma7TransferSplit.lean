import SecondLemma7BridgeImmersion
import SecondLemma7Reduction

/-!
# Lemma 7 for surface 2: splitting the immersion transfer

`SecondLemma7ImmersionTransfer` (`SecondLemma7BridgeImmersion`) is split into two strictly
smaller residuals about a fixed smoothly immersed realization `R` of the interior conformal
structure of `C₂` (`MY = range R.emb`):

* `SecondLemma7HarmonicReadingTransfer` (residual) : the transport `hg = extend R.emb h 0` of a
  smooth `C₂`-harmonic `h` has harmonic chart readings over the cores of `interior MY`. (The
  factorisation `hg ∘ R.emb = h` and the continuity of `hg` on `MY` are proved here.)
* `SecondLemma7SolutionTransfer` (residual) : the solution part (open `N`, weight `s`, constants
  `a, b` and the transported solution `u`, `Φ₀`).
* `secondLemma7ImmersionTransfer_of_split` : `SecondLemma7ImmersionTransfer c` from both.
* `secondLemma7ChartPremise_of_split` : `SecondLemma7ChartPremise c` from both.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

namespace EnlargedConformalRealization

variable {c : ι → RelativelyCompactSurfaceChart M} {hA : OrientedSurfaceCover c}
  {N : InteriorConformalDensity c} (R : EnlargedConformalRealization hA N)

/-- Transport of a real function on `M` to `Y` (zero off the image). -/
def extR (h : M → ℝ) : R.Y → ℝ := Function.extend R.emb h (fun _ => 0)

@[simp] theorem extR_emb (h : M → ℝ) (x : M) : R.extR h (R.emb x) = h x :=
  R.isEmbedding.injective.extend_apply h _ x

theorem extR_img (h : M → ℝ) (y : R.img) : R.extR h y = h (R.homeo.symm y) := by
  conv_lhs => rw [← R.emb_homeo_symm y]
  exact R.extR_emb h _

theorem continuousOn_extR {h : M → ℝ} (hh : Continuous h) :
    ContinuousOn (R.extR h) (range R.emb) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : R.img.domRestrict (R.extR h) = h ∘ R.homeo.symm := funext fun y => R.extR_img h y
  rw [this]
  exact hh.comp R.homeo.symm.continuous

end EnlargedConformalRealization

open HolChartFamily in
/-- **Residual hypothesis (harmonic reading transfer).** For every smoothly immersed realization
`R` of the interior conformal structure of `C₂` and every smooth `C₂`-harmonic `h`, the chart
readings of the transport `R.extR h` are harmonic over the cores of `interior (range R.emb)`.
(Expected: near an interior point `R.emb x` the reading is `h ∘ (local inverse of the chart
reading of R.emb)`, smooth by the inverse function theorem; the chart is `C₂`-conformal there
(`holAt_iff`), so the `C₂`-harmonic `h` reads harmonically.) -/
def SecondLemma7HarmonicReadingTransfer (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c),
      ∀ R : EnlargedConformalRealization hA
          (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient), R.IsSmoothImmersion →
        ∀ h : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → IsChartHarmonic c C₂ h →
          HarmonicReading R.F (range R.emb) (fun i z => R.extR h ((R.F.chart i).symm z))

open HolChartFamily in
/-- **Residual hypothesis (solution transfer).** The solution part of
`SecondLemma7ImmersionTransfer`: for every smoothly immersed realization `R`, an open `N ⊇ MY`
and a smooth `s > 0` over `N` such that for every metric weight `G` (smooth and positive near the
core slices of `MY`) there are `a, b ≥ 0` with the solution transfer for every smooth real
`C₂`-solution `v`. -/
def SecondLemma7SolutionTransfer (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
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

/-- **`SecondLemma7ImmersionTransfer` from the harmonic reading and solution transfers.** -/
theorem secondLemma7ImmersionTransfer_of_split
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hH : SecondLemma7HarmonicReadingTransfer c) (hS : SecondLemma7SolutionTransfer c) :
    SecondLemma7ImmersionTransfer c := by
  intro hA hcover hbd C₂ h₂ R hE
  obtain ⟨N, hN, hMN, s, hs, hs0, hrest⟩ := hS hA hcover hbd C₂ h₂ R hE
  refine ⟨N, hN, hMN, s, hs, hs0, fun G O hG hO hMO hGs hG0 => ?_⟩
  obtain ⟨a, b, ha, hb, hsol⟩ := hrest G O hG hO hMO hGs hG0
  refine ⟨a, b, ha, hb, fun h hh hhh => ?_, hsol⟩
  exact ⟨R.extR h, R.extR_emb h, R.continuousOn_extR hh.continuous,
    hH hA hcover hbd C₂ h₂ R hE h hh hhh⟩

/-- **`SecondLemma7ChartPremise` from the harmonic reading and solution transfers.** -/
theorem secondLemma7ChartPremise_of_split
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hH : SecondLemma7HarmonicReadingTransfer c) (hS : SecondLemma7SolutionTransfer c) :
    SecondLemma7ChartPremise c :=
  secondLemma7ChartPremise_of_realChartBound
    (secondLemma7RealChartBound_of_immersionTransfer
      (secondLemma7ImmersionTransfer_of_split hH hS))

end PLaplaceGenus

#print axioms PLaplaceGenus.secondLemma7ImmersionTransfer_of_split
#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_split
