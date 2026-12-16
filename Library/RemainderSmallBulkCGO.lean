import RemainderSmallBulk
import RemainderSmallCGO

/-!
# Lemma 12, interior part on `M`: the slice comparison for the bulk measure along `ψ`

For the bulk measure `μ = bulkMeasure g ρ = ∑ₖ (φₖ)_* (ρₖ √det gₖ dq|domainₖ)` and the push-in
`toY : M → Y`, read in the charts `chart_i` of a holomorphic chart family `F` covering `X ⊇ ψ M`:

* the pieces `bulkPiece k i = domainₖ ∩ (toY ∘ φₖ)⁻¹ (coreSet i)` (open, covering `domainₖ`);
* the compact hulls `bulkHull k i = coordinateClosureₖ ∩ (toY ∘ φₖ)⁻¹ (chart_i⁻¹ (core i))`;
* the readings `bulkReading k i = cplxCoord ∘ chart_i ∘ toY ∘ φₖ : ℝ² → ℝ²`.

`exists_sliceComparison_bulkMeasure` : if the readings have derivatives `τ'` within the pieces,
continuous with nonzero determinant on the hulls, then `μ` satisfies `SliceComparison` through
`toY` with a finite constant. The only geometric input left is this Jacobian statement for the
chart readings of the push-in `ψ` (up to the boundary of the half-ball domains).
-/

open Set Filter Function MeasureTheory Complex Metric Bornology TopologicalSpace
open scoped Manifold Topology ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

namespace SurfacePushIn

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

variable {ι' : Type*} (F : HolChartFamily (ConformalOpen hA Q) ι')

/-- The pieces of the chart domains read in the core sets of `F`. -/
def bulkPiece (k : ι) (i : ι') : Set ChartPlane :=
  ((c k).domain : Set ChartPlane) ∩
    (fun q => toY hA hU ((c k).coordinates.symm q)) ⁻¹' F.coreSet i

/-- The compact hulls of the pieces. -/
def bulkHull (k : ι) (i : ι') : Set ChartPlane :=
  (c k).coordinateClosure ∩
    (fun q => toY hA hU ((c k).coordinates.symm q)) ⁻¹' ((F.chart i).symm '' F.core i)

/-- The chart readings of the push-in, in real coordinates. -/
def bulkReading (k : ι) (i : ι') (q : ChartPlane) : ChartPlane :=
  cplxCoord (F.chart i (toY hA hU ((c k).coordinates.symm q)))

variable {hA hU F}

theorem continuousOn_toY_coordinates_symm (hψc : Continuous ψ) (k : ι) :
    ContinuousOn (fun q => toY hA hU (Q := Q) ((c k).coordinates.symm q))
      (c k).coordinateClosure :=
  ((hψc.subtype_mk _ : Continuous (toY hA hU (Q := Q)))).comp_continuousOn
    (c k).continuousOn_coordinateClosure_inverse

theorem domain_subset_coordinates_target {k : ι} (hc : (c k).chart ∈ atlas (EuclideanHalfSpace 2) M) :
    ((c k).domain : Set ChartPlane) ⊆ (c k).coordinates.target := by
  rw [← (c k).coordinates_image_source_interior hc]
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
  exact (c k).coordinates.map_source (by
    simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
      using (c k).source_subset hx)

theorem isOpen_bulkPiece (hψc : Continuous ψ) (k : ι) (i : ι') :
    IsOpen (bulkPiece hA hU F k i) :=
  ((continuousOn_toY_coordinates_symm hψc k).mono
    ((c k).domain_subset_coordinateClosure (hA.mem_atlas k))).isOpen_inter_preimage
    (c k).domain.isOpen (F.isOpen_coreSet i)

theorem isCompact_bulkHull [T2Space (ConformalOpen hA Q)] (hψc : Continuous ψ) (k : ι) (i : ι') :
    IsCompact (bulkHull hA hU F k i) := by
  have hcore : IsCompact ((F.chart i).symm '' F.core i) :=
    (F.isCompact_core i).image_of_continuousOn
      ((F.chart i).continuousOn_symm.mono (F.core_subset_target i))
  exact (c k).isCompact_coordinateClosure.of_isClosed_subset
    ((continuousOn_toY_coordinates_symm hψc k).preimage_isClosed_of_isClosed
      (c k).isCompact_coordinateClosure.isClosed hcore.isClosed) inter_subset_left

theorem bulkPiece_subset_bulkHull (k : ι) (i : ι') :
    bulkPiece hA hU F k i ⊆ bulkHull hA hU F k i :=
  inter_subset_inter ((c k).domain_subset_coordinateClosure (hA.mem_atlas k))
    (preimage_mono (image_mono interior_subset))

theorem mem_of_mem_bulkPiece {X : Set (ConformalOpen hA Q)} (hψX : ∀ x, toY hA hU x ∈ interior X)
    {k : ι} {i : ι'} {q : ChartPlane} (hq : q ∈ bulkPiece hA hU F k i) :
    toY hA hU ((c k).coordinates.symm q) ∈ (F.chart i).source ∧
      F.chart i (toY hA hU ((c k).coordinates.symm q)) ∈ F.coreSlice X i := by
  have hy := hq.2
  refine ⟨F.coreSet_subset_source i hy, ?_⟩
  obtain ⟨w, hw, hwy⟩ := hy
  have hwt : w ∈ (F.chart i).target := F.core_subset_target i (interior_subset hw)
  simp only at hwy
  rw [← hwy, (F.chart i).right_inv hwt]
  refine ⟨interior_subset hw, ?_⟩
  rw [mem_preimage, hwy]
  exact interior_subset (hψX _)

theorem bulk_cover {X : Set (ConformalOpen hA Q)} (hF : F.covers X)
    (hψX : ∀ x, toY hA hU x ∈ interior X) (k : ι) :
    ((c k).domain : Set ChartPlane) ⊆ ⋃ i, bulkPiece hA hU F k i := by
  intro q hq
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hF (interior_subset (hψX ((c k).coordinates.symm q))))
  exact mem_iUnion.2 ⟨i, hq, hi⟩

theorem injOn_bulkReading (hinj : Injective ψ) (k : ι) (i : ι') :
    InjOn (bulkReading hA hU F k i) (bulkPiece hA hU F k i) := by
  intro q₁ h₁ q₂ h₂ he
  have hs₁ := F.coreSet_subset_source i h₁.2
  have hs₂ := F.coreSet_subset_source i h₂.2
  have e1 : F.chart i (toY hA hU ((c k).coordinates.symm q₁)) =
      F.chart i (toY hA hU ((c k).coordinates.symm q₂)) := cplxCoord.injective he
  have e2 := (F.chart i).injOn hs₁ hs₂ e1
  have e3 : ψ ((c k).coordinates.symm q₁) = ψ ((c k).coordinates.symm q₂) := by
    have := congrArg ConformalOpen.val e2
    simpa using this
  exact (c k).coordinates.symm.injOn (domain_subset_coordinates_target (hA.mem_atlas k) h₁.1)
    (domain_subset_coordinates_target (hA.mem_atlas k) h₂.1) (hinj e3)

/-- **The slice comparison for the bulk measure along `ψ`**, from the Jacobian statement for the
chart readings of `ψ`. -/
theorem exists_sliceComparison_bulkMeasure [Fintype ι] [Fintype ι'] [MeasurableSpace M]
    [BorelSpace M] (g : SurfaceMetricInCharts c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hψc : Continuous ψ) (hinj : Injective ψ) {X : Set (ConformalOpen hA Q)} (hF : F.covers X)
    (hψX : ∀ x, toY hA hU x ∈ interior X)
    (τ' : ι → ι' → ChartPlane → ChartPlane →L[ℝ] ChartPlane)
    (hτ : ∀ k i, ∀ q ∈ bulkPiece hA hU F k i,
      HasFDerivWithinAt (bulkReading hA hU F k i) (τ' k i q) (bulkPiece hA hU F k i) q)
    (hτc : ∀ k i, ContinuousOn (τ' k i) (bulkHull hA hU F k i))
    (hdet : ∀ k i, ∀ q ∈ bulkHull hA hU F k i, (τ' k i q).det ≠ 0) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ F.SliceComparison X (bulkMeasure g ρ) (toY hA hU) C := by
  have hb : ∀ k, ∃ B, ∀ q ∈ ((c k).domain : Set ChartPlane), bulkChartDensity g ρ k q ≤ B := by
    intro k
    obtain ⟨B, hB⟩ := (c k).isCompact_coordinateClosure.exists_bound_of_continuousOn
      (continuousOn_bulkChartDensity g ρ k)
    exact ⟨B, fun q hq => (le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.le.trans
        (hB q ((c k).domain_subset_coordinateClosure (hA.mem_atlas k) hq)))⟩
  choose B hB using hb
  have hB' : ∀ k, ∀ q ∈ ((c k).domain : Set ChartPlane), bulkChartDensity g ρ k q ≤ ∑ j, |B j| :=
    fun k q hq => (hB k q hq).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)))
  exact HolChartFamily.exists_sliceComparison_sum_pushDensity
    (fun k => ((c k).domain : Set ChartPlane)) (fun k => (c k).domain.isOpen.measurableSet)
    (fun k => (c k).coordinates.symm)
    (fun k => (c k).continuousOn_coordinateClosure_inverse.mono
      ((c k).domain_subset_coordinateClosure (hA.mem_atlas k)))
    (bulkChartDensity g ρ) hB' (toY hA hU) (bulkPiece hA hU F)
    (fun k i => (isOpen_bulkPiece hψc k i).measurableSet) (bulk_cover hF hψX)
    (fun k i q hq => mem_of_mem_bulkPiece hψX hq) (bulkHull hA hU F)
    (fun k i => isCompact_bulkHull hψc k i) (fun k i => bulkPiece_subset_bulkHull k i) τ' hτ hτc
    hdet (fun k i => injOn_bulkReading hinj k i)

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.SurfacePushIn.exists_sliceComparison_bulkMeasure
