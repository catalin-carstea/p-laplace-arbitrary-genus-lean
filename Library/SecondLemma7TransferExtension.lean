import SecondLemma7TransferResidual
import FixedFactorBridge

/-!
# Lemma 7 for surface 2: the weight `s` from the extension of functions

The weight `s` of `SecondLemma7ExtensionPremise` is the extension of the smooth positive
conformal scale `σ = (det C₂)^{1/4}` of `M` (`exists_conformalScale`), with `N` shrunk to where
the extension is positive. Hence the extension premise reduces to the extension of smooth
functions alone:

* `SecondLemma7FunctionExtensionPremise` (residual) : an open `N ⊇ MY` such that every smooth
  `f : M → ℝ` extends to a function on `Y` smooth over `N`.
* `secondLemma7ExtensionPremise_of_function`.
* `secondLemma7ImmersionTransfer_of_function`, `secondLemma7ChartPremise_of_function` : the
  deliverables from the function extension and comparison premises.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

open HolChartFamily in
/-- **Residual hypothesis (smooth extension of functions past `MY`).** For every smoothly
immersed realization `R` of the interior conformal structure of `C₂` there is an open `N ⊇ MY`
such that every smooth `f : M → ℝ` is `F ∘ R.emb` for some `F : Y → ℝ` smooth in the charts over
`N`. (Expected: Seeley extension of the chart readings of `f` along the chart readings of
`R.emb`, smooth immersions up to the boundary, glued by a partition of unity on `Y`.) -/
def SecondLemma7FunctionExtensionPremise (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c),
      ∀ R : EnlargedConformalRealization hA
          (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient), R.IsSmoothImmersion →
        ∃ N : Set R.Y, IsOpen N ∧ range R.emb ⊆ N ∧
        ∀ f : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f →
          ∃ F : R.Y → ℝ, (∀ i, ContDiffOn ℝ ∞ (R.F.chartRead F i) (R.F.openSlice N i)) ∧
            ∀ x, F (R.emb x) = f x

/-- **The extension premise from the extension of functions.** -/
theorem secondLemma7ExtensionPremise_of_function {c : ι → RelativelyCompactSurfaceChart M}
    [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hX : SecondLemma7FunctionExtensionPremise c) : SecondLemma7ExtensionPremise c := by
  intro hA hcover hbd C₂ h₂ R hE
  obtain ⟨N₀, hN₀, hMN₀, hext⟩ := hX hA hcover hbd C₂ h₂ R hE
  -- the conformal scale `σ = (det C₂)^{1/4}` on `M`
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) isClosed_univ
    (fun i => (c i).source) (fun i => (c i).isOpen_source) (by
      intro x _
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ i, (c i).innerSource)
      exact mem_iUnion.2 ⟨i, (c i).innerSource_subset_source hi⟩)
  obtain ⟨σ, hσ, hσpos, hσK⟩ := exists_conformalScale hA.mem_atlas hA.orient hcover ρ hρ C₂ h₂
  obtain ⟨S, hS, hSσ⟩ := hext σ hσ
  -- shrink `N₀` to where `S > 0`, inside the chart sources
  set N : Set R.Y := {p | p ∈ N₀ ∧ (∃ i, p ∈ (R.F.chart i).source) ∧ 0 < S p}
  have hcontS : ∀ p ∈ N₀, ∀ i, p ∈ (R.F.chart i).source → ContinuousAt S p := by
    intro p hp i hpi
    have hz : R.F.chart i p ∈ R.F.openSlice N₀ i :=
      ⟨(R.F.chart i).map_source hpi, by
        show (R.F.chart i).symm (R.F.chart i p) ∈ N₀
        rw [(R.F.chart i).left_inv hpi]; exact hp⟩
    have h1 : ContinuousAt (R.F.chartRead S i) (R.F.chart i p) :=
      ((hS i).continuousOn).continuousAt
        ((HolChartFamily.isOpen_openSlice hN₀ i).mem_nhds hz)
    have h2 : ContinuousAt (fun q => R.F.chartRead S i (R.F.chart i q)) p :=
      h1.comp (f := fun q => R.F.chart i q) ((R.F.chart i).continuousAt hpi)
    refine h2.congr ?_
    filter_upwards [(R.F.chart i).open_source.mem_nhds hpi] with q hq
    show S ((R.F.chart i).symm (R.F.chart i q)) = S q
    rw [(R.F.chart i).left_inv hq]
  have hNo : IsOpen N := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hp, ⟨i, hpi⟩, hSp⟩
    have hpos : ∀ᶠ q in 𝓝 p, 0 < S q :=
      (hcontS p hp i hpi).eventually (lt_mem_nhds hSp)
    filter_upwards [hN₀.mem_nhds hp, (R.F.chart i).open_source.mem_nhds hpi, hpos]
      with q hq hqi hqS
    exact ⟨hq, ⟨i, hqi⟩, hqS⟩
  have hMN : range R.emb ⊆ N := by
    rintro _ ⟨x, rfl⟩
    refine ⟨hMN₀ (mem_range_self x), R.setting.exists_source (mem_range_self x), ?_⟩
    rw [hSσ]; exact hσpos x
  have hNN₀ : N ⊆ N₀ := fun p hp => hp.1
  have hsl : ∀ i, R.F.openSlice N i ⊆ R.F.openSlice N₀ i := fun i z hz => ⟨hz.1, hNN₀ hz.2⟩
  refine ⟨N, hNo, hMN, S, fun i => (hS i).mono (hsl i), fun p hp => hp.2.2, ?_, ?_⟩
  · intro k q hq
    rw [hSσ]
    have h1 := hσK k q ((c k).domain_subset_coordinateClosure (hA.mem_atlas k) hq)
    rw [← h1, Real.sqrt_sq (hσpos _).le]
  · intro v hv
    obtain ⟨u, hu, huv⟩ := hext v hv
    refine ⟨u, fun i => ?_, huv⟩
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hu i)).mono (hsl i)

/-- **`SecondLemma7ImmersionTransfer` from the function extension and comparison premises.** -/
theorem secondLemma7ImmersionTransfer_of_function {c : ι → RelativelyCompactSurfaceChart M}
    [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hX : SecondLemma7FunctionExtensionPremise c) (hC : SecondLemma7ComparisonPremise c) :
    SecondLemma7ImmersionTransfer c :=
  secondLemma7ImmersionTransfer_of_premises (secondLemma7ExtensionPremise_of_function hX) hC

/-- **`SecondLemma7ChartPremise` from the function extension and comparison premises.** -/
theorem secondLemma7ChartPremise_of_function {c : ι → RelativelyCompactSurfaceChart M}
    [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hX : SecondLemma7FunctionExtensionPremise c) (hC : SecondLemma7ComparisonPremise c) :
    SecondLemma7ChartPremise c :=
  secondLemma7ChartPremise_of_premises (secondLemma7ExtensionPremise_of_function hX) hC

end PLaplaceGenus

#print axioms PLaplaceGenus.secondLemma7ExtensionPremise_of_function
#print axioms PLaplaceGenus.secondLemma7ImmersionTransfer_of_function
#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_function
