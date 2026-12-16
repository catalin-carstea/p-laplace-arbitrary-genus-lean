import SecondLemma7TransferLocal

/-!
# Lemma 7 for surface 2: the harmonic reading transfer is a pointwise statement

`SecondLemma7HarmonicReadingTransfer` asks for `C²` regularity and vanishing Laplacian of the
chart readings of `R.extR h` on the open sets `coreOpenSlice (interior MY) i`. Both are local:
it suffices to have them at every chart point `chart i (R.emb x)` of an interior point `x` of `M`.

* `SecondLemma7HarmonicPointTransfer` (residual) : the pointwise statement.
* `secondLemma7HarmonicReadingTransfer_of_point`.
* `secondLemma7ImmersionTransfer_of_point`, `secondLemma7ChartPremise_of_point` : the composites
  from the pointwise harmonic transfer and `SecondLemma7SolutionTransferLocal`.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology Laplacian

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- **Residual hypothesis (pointwise harmonic transfer).** For every smoothly immersed
realization `R` of the interior conformal structure of `C₂`, every smooth `C₂`-harmonic `h`,
every chart `i` of `R` and every interior point `x` of `M` with `R.emb x` in the chart source, the
chart reading `z ↦ R.extR h ((chart i).symm z)` is `C²` at `chart i (R.emb x)` with vanishing
Laplacian there. (Near `R.emb x` the reading is `h` composed with the local inverse of the chart
reading of `R.emb`, a `C₂`-conformal local diffeomorphism.) -/
def SecondLemma7HarmonicPointTransfer (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c),
      ∀ R : EnlargedConformalRealization hA
          (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient), R.IsSmoothImmersion →
        ∀ h : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → IsChartHarmonic c C₂ h →
          ∀ (i : R.κ) (x : M), x ∈ (𝓡∂ 2).interior M → R.emb x ∈ (R.F.chart i).source →
            ContDiffAt ℝ 2 (fun z => R.extR h ((R.F.chart i).symm z))
                (R.F.chart i (R.emb x)) ∧
              Δ (fun z => R.extR h ((R.F.chart i).symm z)) (R.F.chart i (R.emb x)) = 0

/-- **The harmonic reading transfer from the pointwise statement.** -/
theorem secondLemma7HarmonicReadingTransfer_of_point
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hP : SecondLemma7HarmonicPointTransfer c) : SecondLemma7HarmonicReadingTransfer c := by
  intro hA hcover hbd C₂ h₂ R hE h hh hhh
  have key : ∀ i, ∀ z ∈ R.F.coreOpenSlice (interior (range R.emb)) i,
      ContDiffAt ℝ 2 (fun z => R.extR h ((R.F.chart i).symm z)) z ∧
        Δ (fun z => R.extR h ((R.F.chart i).symm z)) z = 0 := by
    intro i z hz
    obtain ⟨x, hx, hxz⟩ := R.exists_of_mem_interior hz.2.2
    have hsrc : R.emb x ∈ (R.F.chart i).source := by
      rw [hxz]; exact (R.F.chart i).map_target hz.2.1
    have hzx : R.F.chart i (R.emb x) = z := by
      rw [hxz]; exact (R.F.chart i).right_inv hz.2.1
    have := hP hA hcover hbd C₂ h₂ R hE h hh hhh i x hx hsrc
    rwa [hzx] at this
  exact ⟨fun i z hz => (key i z hz).1.contDiffWithinAt, fun i z hz => (key i z hz).2⟩

/-- **`SecondLemma7ImmersionTransfer`** from the pointwise harmonic transfer and the pointwise
solution transfer. -/
theorem secondLemma7ImmersionTransfer_of_point
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hH : SecondLemma7HarmonicPointTransfer c) (hS : SecondLemma7SolutionTransferLocal c) :
    SecondLemma7ImmersionTransfer c :=
  secondLemma7ImmersionTransfer_of_local (secondLemma7HarmonicReadingTransfer_of_point hH) hS

/-- **`SecondLemma7ChartPremise`** from the pointwise harmonic transfer and the pointwise
solution transfer. -/
theorem secondLemma7ChartPremise_of_point
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hH : SecondLemma7HarmonicPointTransfer c) (hS : SecondLemma7SolutionTransferLocal c) :
    SecondLemma7ChartPremise c :=
  secondLemma7ChartPremise_of_local (secondLemma7HarmonicReadingTransfer_of_point hH) hS

end PLaplaceGenus

#print axioms PLaplaceGenus.secondLemma7HarmonicReadingTransfer_of_point
#print axioms PLaplaceGenus.secondLemma7ImmersionTransfer_of_point
#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_point
