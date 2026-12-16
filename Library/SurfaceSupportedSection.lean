import RelativeLocalization
import SurfaceMultiplier
import SurfaceSobolevAtlas

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Gradient

namespace PLaplaceGenus

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem chartChange_eq_coordinates_symm (c d : RelativelyCompactSurfaceChart M)
    (q : ChartPlane) : c.coordinateChange d q = d.coordinates (c.coordinates.symm q) := rfl

set_option maxHeartbeats 1100000 in
/-- A Sobolev section from a target chart, multiplied by a smooth surface
cutoff supported there, induces a bounded section on the source chart. -/
theorem exists_supportedChartTransferL (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ q ∈ (c.coordinateChange d).source,
      0 < (fderivWithin ℝ (c.coordinateChange d) (c.coordinateChange d).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {ρ : M → ℝ} (hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ) (hsupp : tsupport ρ ⊆ d.source) :
    ∃ T : W1p volume d.domain p →L[ℝ] W1p volume c.domain p,
      ∀ u, W1p.value (T u) =ᵐ[volume.restrict (c.domain : Set ChartPlane)]
        fun q => ρ (c.coordinates.symm q) * W1p.value u (d.coordinates (c.coordinates.symm q)) := by
  let U := c.overlapOpen d hc
  let V := d.overlapOpen c hd
  let A := c.orientedOverlap d hc hd horient
  let ψ := ρ ∘ c.coordinates.symm
  have hU : U ≤ c.domain := c.overlapInterior_subset_domain d hc
  have hV : V ≤ d.domain := d.overlapInterior_subset_domain c hd
  obtain ⟨hψ, B, hB, hbound⟩ := c.coordinateWeight_contDiffOn_bounds hc hρ
  have hψU : ContDiffOn ℝ ∞ ψ U := hψ.mono hU
  have hψB (q : ChartPlane) (hq : q ∈ U) : |ψ q| ≤ B := (hbound q (hU hq)).1
  have hgradB (q : ChartPlane) (hq : q ∈ U) : ‖∇ ψ q‖ ≤ B := (hbound q (hU hq)).2
  have hsupport : (c.domain : Set ChartPlane) ∩ tsupport ψ ⊆ U :=
    c.coordinateWeight_relativeSupport hc hsupp
  let L : W1p volume U p →L[ℝ] W1p volume c.domain p :=
    W1p.localizeOnL hU ψ hψU hB hψB hgradB hsupport
  let P : W1p volume d.domain p →L[ℝ] W1p volume U p :=
    (A.pullback hp).comp (W1p.restrictL hV)
  refine ⟨L.comp P, fun u => ?_⟩
  have hP : W1p.value (P u) =ᵐ[volume.restrict (U : Set ChartPlane)]
      W1p.value u ∘ A.toFun := A.value_pullback_restrictL_ae hp hV u
  have hP' := (ae_restrict_iff' U.isOpen.measurableSet).1 hP
  refine (W1p.value_localizeOnL_ae hU hψU hB hψB hgradB hsupport (P u)).trans ?_
  filter_upwards [ae_restrict_of_ae (s := (c.domain : Set ChartPlane)) hP',
    ae_restrict_mem c.domain.isOpen.measurableSet] with q hq hqd
  by_cases hqU : q ∈ U
  · rw [indicator_of_mem hqU, hq hqU]
    change ψ q • W1p.value u (c.coordinateChange d q) = _
    rw [chartChange_eq_coordinates_symm c d q, smul_eq_mul]
    rfl
  · rw [indicator_of_notMem hqU]
    have hψ0 : ψ q = 0 := image_eq_zero_of_notMem_tsupport (fun hqψ => hqU (hsupport ⟨hqd, hqψ⟩))
    change 0 = ψ q * _
    rw [hψ0, zero_mul]

set_option maxHeartbeats 1500000 in
/-- A weighted chart section whose cutoff is supported in its chart
extends to a compatible Sobolev section of the finite atlas. -/
theorem exists_supportedAtlasSectionL {ι : Type*} [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (j : ι) {ρ : M → ℝ} (hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hsupp : tsupport ρ ⊆ (c j).source) :
    let a := toSobolevChartFamily c hc horient
    ∃ G : W1p volume (c j).domain p →L[ℝ] a.compatibleSubmodule hp,
      ∀ u i, W1p.value ((G u).1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
        fun q => ρ ((c i).coordinates.symm q) * W1p.value u ((c j).coordinates ((c i).coordinates.symm q)) := by
  let a := toSobolevChartFamily c hc horient
  choose T hT using fun i => exists_supportedChartTransferL (c i) (c j) (hc i) (hc j)
    (horient i j) hp hρ hsupp
  let C : W1p volume (c j).domain p →L[ℝ] (a.Sections (p := p)) := ContinuousLinearMap.pi T
  have hC (u : W1p volume (c j).domain p) : C u ∈ a.compatibleSubmodule hp := by
    apply a.mem_compatibleSubmodule_of_value_overlap hp
    intro i k
    have hi := ae_mono (Measure.restrict_mono_set volume (a.source_le i k)) (hT i u)
    have hk := (a.transition i k).ae_comp
      (ae_mono (Measure.restrict_mono_set volume (a.target_le i k)) (hT k u))
    filter_upwards [hi, hk,
      ae_restrict_mem (μ := (volume : Measure ChartPlane)) (a.overlapSource i k).isOpen.measurableSet]
      with q hqi hqk hq
    change W1p.value (T k u) ((c i).coordinateChange (c k) q) =
      ρ ((c k).coordinates.symm ((c i).coordinateChange (c k) q)) *
        W1p.value u ((c j).coordinates ((c k).coordinates.symm ((c i).coordinateChange (c k) q))) at hqk
    change W1p.value (T i u) q = W1p.value (T k u) ((c i).coordinateChange (c k) q)
    rw [hqi, hqk]
    rw [symm_coordinateChange_eq hq]
  exact ⟨C.codRestrict (a.compatibleSubmodule hp) hC, fun u i => hT i u⟩

end RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_supportedChartTransferL
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_supportedAtlasSectionL

end PLaplaceGenus
