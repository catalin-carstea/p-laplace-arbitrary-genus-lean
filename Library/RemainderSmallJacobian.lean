import RemainderSmallBulkCGO

/-!
# Lemma 12, interior part on `M`: the Jacobian of the chart readings of the push-in

* `isInvertible_fderivWithin_chartReading` : for a smooth `ψ : M → M` with bijective `mfderiv` at
  `x` (boundary points included), the one-sided derivative of its chart reading
  `b ∘ ψ ∘ a⁻¹` (within the closed half-plane) is invertible at `a x`.
-/

open Set Filter Function MeasureTheory Complex Metric Bornology TopologicalSpace
open scoped Manifold Topology ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

theorem det_ne_zero_of_isInvertible {f : ChartPlane →L[ℝ] ChartPlane} (hf : f.IsInvertible) :
    f.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := hf
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

theorem isInvertible_fderivWithin_chartReading {ψ : M → M}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) {a b : RelativelyCompactSurfaceChart M}
    (ha : a.chart ∈ atlas (EuclideanHalfSpace 2) M) (hb : b.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {x : M} (hx : x ∈ a.chart.source) (hψx : ψ x ∈ b.chart.source)
    (hbij : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) :
    (fderivWithin ℝ (b.coordinates ∘ ψ ∘ a.coordinates.symm) (range (𝓡∂ 2))
      (a.coordinates x)).IsInvertible := by
  have : IsManifold (𝓡∂ 2) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hma := IsManifold.subset_maximalAtlas (I := 𝓡∂ 2) (n := 1) ha
  have hmb := IsManifold.subset_maximalAtlas (I := 𝓡∂ 2) (n := 1) hb
  set z := a.coordinates x with hzdef
  have hz : z ∈ (a.chart.extend (𝓡∂ 2)).target :=
    (a.chart.extend (𝓡∂ 2)).map_source (by simpa using hx)
  have hsx : a.coordinates.symm z = x := a.chart.extend_left_inv hx
  have hdsymm : MDifferentiableWithinAt 𝓘(ℝ, ChartPlane) (𝓡∂ 2) a.coordinates.symm
      (range (𝓡∂ 2)) z := mdifferentiableWithinAt_extend_symm hma hz
  have hψd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ (a.coordinates.symm z) := by
    rw [hsx]; exact (hψ x).mdifferentiableAt (by simp)
  have hbd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ChartPlane) b.coordinates
      (ψ (a.coordinates.symm z)) := by
    rw [hsx]; exact b.chart.mdifferentiableAt_extend hmb hψx
  have U : UniqueMDiffWithinAt 𝓘(ℝ, ChartPlane) (range (𝓡∂ 2)) z :=
    (𝓡∂ 2).uniqueMDiffOn _ (a.chart.extend_target_subset_range hz)
  have h1 := mfderiv_comp_mfderivWithin z hψd hdsymm U
  have h2 := mfderiv_comp_mfderivWithin z hbd (hψd.comp_mdifferentiableWithinAt z hdsymm) U
  have hψi : (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (a.coordinates.symm z)).IsInvertible := by
    rw [hsx]; exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, rfl⟩
  have hR1 : (mfderivWithin 𝓘(ℝ, ChartPlane) (𝓡∂ 2) (ψ ∘ a.coordinates.symm) (range (𝓡∂ 2))
      z).IsInvertible := by
    rw [h1]; exact hψi.comp (isInvertible_mfderivWithin_extend_symm hma hz)
  have hR2 : (mfderivWithin 𝓘(ℝ, ChartPlane) 𝓘(ℝ, ChartPlane)
      (b.coordinates ∘ ψ ∘ a.coordinates.symm) (range (𝓡∂ 2)) z).IsInvertible := by
    rw [h2]
    exact (isInvertible_mfderiv_extend hmb (by simp only [Function.comp_apply, hsx]; exact hψx)).comp hR1
  have hR := hR2.bijective
  rw [mfderivWithin_eq_fderivWithin] at hR
  set T := fderivWithin ℝ (b.coordinates ∘ ψ ∘ a.coordinates.symm) (range (𝓡∂ 2)) z
  have hT : Bijective T := by
    have e : ⇑T = (NormedSpace.fromTangentSpace _) ∘
        ⇑((NormedSpace.fromTangentSpace ((b.coordinates ∘ ψ ∘ a.coordinates.symm) z)).symm.toContinuousLinearMap ∘L
          T ∘L (NormedSpace.fromTangentSpace z).toContinuousLinearMap) ∘
          (NormedSpace.fromTangentSpace z).symm := by
      funext v; simp
    rw [e]
    exact (ContinuousLinearEquiv.bijective _).comp (hR.comp (ContinuousLinearEquiv.bijective _))
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap hT).toContinuousLinearEquiv, rfl⟩

/-! ### The chart readings of the push-in in the isothermal charts of `Y` -/

namespace SurfacePushIn

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  {hA : OrientedSurfaceCover c} {ψ : M → M}
  {U : Opens M} {hU : range ψ ⊆ (U : Set M)} {Q : OpenConformalDensity c U}
  {ι' : Type*} {F : HolChartFamily (ConformalOpen hA Q) ι'}

/-- The isothermal map `e` of an isothermal chart, in real coordinates. -/
def isoReading (D : IsothermalOpenChartData Q) (p : ChartPlane) : ChartPlane :=
  cplxCoord (D.map (chartComplexIso p))

/-- Its inverse. -/
def isoReadingInv (D : IsothermalOpenChartData Q) (p : ChartPlane) : ChartPlane :=
  chartComplexIso.symm (D.map.symm (cplxCoord.symm p))

theorem contDiff_isoReading (D : IsothermalOpenChartData Q) : ContDiff ℝ 1 (isoReading D) :=
  cplxCoord.contDiff.comp (D.contDiff_map.comp chartComplexIso.contDiff)

theorem contDiff_isoReadingInv (D : IsothermalOpenChartData Q) :
    ContDiff ℝ 1 (isoReadingInv D) :=
  chartComplexIso.symm.contDiff.comp (D.contDiff_symm.comp cplxCoord.symm.contDiff)

theorem isInvertible_fderiv_isoReading (D : IsothermalOpenChartData Q) (p : ChartPlane) :
    (fderiv ℝ (isoReading D) p).IsInvertible := by
  have hL := ((contDiff_isoReading D).differentiable one_ne_zero)
  have hLi := ((contDiff_isoReadingInv D).differentiable one_ne_zero)
  have e1 : isoReadingInv D ∘ isoReading D = id := funext fun p => by
    simp [isoReading, isoReadingInv]
  have e2 : isoReading D ∘ isoReadingInv D = id := funext fun p => by
    simp [isoReading, isoReadingInv]
  have h1 := (hLi (isoReading D p)).hasFDerivAt.comp p (hL p).hasFDerivAt
  rw [e1] at h1
  have h1' := h1.unique (hasFDerivAt_id p)
  have h2 := (hL (isoReadingInv D (isoReading D p))).hasFDerivAt.comp (isoReading D p)
    (hLi (isoReading D p)).hasFDerivAt
  rw [e2] at h2
  have hp : isoReadingInv D (isoReading D p) = p := congrFun e1 p
  rw [hp] at h2
  have h2' := h2.unique (hasFDerivAt_id _)
  exact ContinuousLinearMap.IsInvertible.of_inverse h2' h1'

theorem domain_subset_range (k : ι) :
    ((c k).domain : Set ChartPlane) ⊆ range (𝓡∂ 2) := by
  intro q hq
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact le_of_lt (show 0 < q 0 from hq.2)

/-- **The Jacobian statement for the chart readings of the push-in.** For a smooth `ψ` with
bijective `mfderiv` everywhere (boundary points included), the readings
`bulkReading k i = chart_i ∘ ψ ∘ φₖ` have derivatives within the pieces which are continuous with
nonzero determinant on the compact hulls. -/
theorem exists_bulkReading_jacobian (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) :
    ∃ τ' : ι → ι' → ChartPlane → ChartPlane →L[ℝ] ChartPlane,
      (∀ k i, ∀ q ∈ bulkPiece hA hU F k i,
        HasFDerivWithinAt (bulkReading hA hU F k i) (τ' k i q) (bulkPiece hA hU F k i) q) ∧
      (∀ k i, ContinuousOn (τ' k i) (bulkHull hA hU F k i)) ∧
      (∀ k i, ∀ q ∈ bulkHull hA hU F k i, (τ' k i q).det ≠ 0) := by
  have hat : ∀ i, ∃ (D : IsothermalOpenChartData Q) (hne : Nonempty U),
      F.chart i = ConformalOpen.isothermalChart hA Q D hne := fun i =>
    (ConformalOpen.mem_atlas_iff hA Q _).1 (F.chart_mem_atlas i)
  choose D hne hch using hat
  set Fψ : ι → ι' → ChartPlane → ChartPlane :=
    fun k i => (c (D i).idx).coordinates ∘ ψ ∘ (c k).coordinates.symm with hFψ
  have hread : ∀ k i, bulkReading hA hU F k i = isoReading (D i) ∘ Fψ k i := by
    intro k i
    funext q
    simp only [bulkReading, hch, ConformalOpen.isothermalChart_apply, isoReading, val_toY, hFψ,
      Function.comp_apply]
  -- the points of the hulls
  have hpt : ∀ k i, ∀ q ∈ bulkHull hA hU F k i,
      (c k).coordinates.symm q ∈ (c k).chart.source ∧
      ψ ((c k).coordinates.symm q) ∈ (c (D i).idx).chart.source ∧
      (c k).coordinates ((c k).coordinates.symm q) = q ∧ q ∈ range (𝓡∂ 2) := by
    intro k i q hq
    obtain ⟨⟨y, hy, rfl⟩, hyY⟩ := hq
    have hys : y ∈ (c k).chart.source := (c k).compact_closure_source.2 hy
    have hsy : (c k).coordinates.symm ((c k).coordinates y) = y := (c k).chart.extend_left_inv hys
    refine ⟨by rw [hsy]; exact hys, ?_, by rw [hsy], ⟨(c k).chart y, rfl⟩⟩
    rw [hsy]
    obtain ⟨w, hw, hwy⟩ := hyY
    simp only [hsy] at hwy
    have hsrc : toY hA hU y ∈ (F.chart i).source := by
      rw [← hwy]; exact (F.chart i).map_target (F.core_subset_target i hw)
    rw [hch, ConformalOpen.isothermalChart_source] at hsrc
    exact (c (D i).idx).source_subset hsrc.1.1
  have hF : ∀ k i, ∀ q ∈ bulkHull hA hU F k i,
      ContDiffWithinAt ℝ ∞ (Fψ k i) (range (𝓡∂ 2)) q := by
    intro k i q hq
    obtain ⟨hx, hψx, hq', -⟩ := hpt k i q hq
    have h := ((contMDiffAt_iff_chartReading (hA.mem_atlas k) (hA.mem_atlas (D i).idx) hx
      hψx).1 (hψ _)).2
    rwa [hq'] at h
  refine ⟨fun k i q => fderiv ℝ (isoReading (D i)) (Fψ k i q) ∘L
    fderivWithin ℝ (Fψ k i) (range (𝓡∂ 2)) q, ?_, ?_, ?_⟩
  · intro k i q hq
    have hr : range (𝓡∂ 2) ∈ 𝓝 q :=
      mem_of_superset ((c k).domain.isOpen.mem_nhds hq.1) (domain_subset_range k)
    have hFd := ((hF k i q (bulkPiece_subset_bulkHull k i hq)).contDiffAt hr).differentiableAt
      (by simp)
    rw [hread]
    show HasFDerivWithinAt _ (fderiv ℝ (isoReading (D i)) (Fψ k i q) ∘L
      fderivWithin ℝ (Fψ k i) (range (𝓡∂ 2)) q) _ q
    rw [fderivWithin_of_mem_nhds hr]
    exact ((((contDiff_isoReading (D i)).differentiable one_ne_zero) _).hasFDerivAt.comp q
      hFd.hasFDerivAt).hasFDerivWithinAt
  · intro k i q hq
    obtain ⟨-, -, -, hqr⟩ := hpt k i q hq
    have hFq := hF k i q hq
    have hcw : ContinuousWithinAt (fderivWithin ℝ (Fψ k i) (range (𝓡∂ 2))) (range (𝓡∂ 2)) q :=
      (hFq.fderivWithin_right (m := 0) (𝓡∂ 2).uniqueDiffOn (by simp) hqr).continuousWithinAt
    have hLc := ((contDiff_isoReading (D i)).continuous_fderiv one_ne_zero).continuousAt
      (x := Fψ k i q)
    have h := (hLc.comp_continuousWithinAt hFq.continuousWithinAt).clm_comp hcw
    refine h.mono fun q' hq' => (hpt k i q' hq').2.2.2
  · intro k i q hq
    obtain ⟨hx, hψx, hq', -⟩ := hpt k i q hq
    refine det_ne_zero_of_isInvertible ((isInvertible_fderiv_isoReading (D i) _).comp ?_)
    have h := isInvertible_fderivWithin_chartReading hψ (hA.mem_atlas k)
      (hA.mem_atlas (D i).idx) hx hψx (hbij _)
    rwa [hq'] at h

/-- **The slice comparison for the bulk measure along the push-in**, unconditionally. -/
theorem exists_sliceComparison_bulkMeasure_of_pushIn [Fintype ι] [Fintype ι'] [MeasurableSpace M]
    [BorelSpace M] (g : SurfaceMetricInCharts c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) {X : Set (ConformalOpen hA Q)}
    (hF : F.covers X) (hψX : ∀ x, toY hA hU x ∈ interior X) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ F.SliceComparison X (bulkMeasure g ρ) (toY hA hU) C := by
  obtain ⟨τ', hτ, hτc, hdet⟩ := exists_bulkReading_jacobian (F := F) (hU := hU) hψ hbij
  exact exists_sliceComparison_bulkMeasure g ρ hψ.continuous hinj hF hψX τ' hτ hτc hdet

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.isInvertible_fderivWithin_chartReading
#print axioms PLaplaceGenus.SurfacePushIn.exists_bulkReading_jacobian
#print axioms PLaplaceGenus.SurfacePushIn.exists_sliceComparison_bulkMeasure_of_pushIn
