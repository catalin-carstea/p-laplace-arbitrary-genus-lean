import SurfaceC1SingularAdmissible
import SurfaceRectangleGlobalTrace
import AtlasSingularDensityTransport

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology Gradient

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private abbrev Plane := ℝ × ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_ne_top

/-- A verified weak-gradient representative on a noncritical patch.
The rest of the surface can contain a critical set. -/
structure SurfaceNoncriticalPatch (u : Vp) (U : Set M) where
  value : ι → ChartPlane → Covector
  continuousOn : ∀ i, ContinuousOn (value i) ((c i).coordinateClosure ∩ (c i).coordinates.symm ⁻¹' U)
  ne_zero : ∀ i q, q ∈ (c i).coordinateClosure → (c i).coordinates.symm q ∈ U → value i q ≠ 0
  gradient_ae : ∀ i, ∀ᵐ q ∂(a).chartMeasure i, (c i).coordinates.symm q ∈ U →
    WithLp.ofLp (W1p.gradient (u.val i) q) = value i q

variable {hc horient hpTop}

/-- The unpartitioned continuous conductivity matrix on the collar. -/
def SurfaceNoncriticalPatch.coeff {u : Vp} {U : Set M} (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (i : ι) (q : ChartPlane) : Mat₂ :=
  σ ((c i).coordinates.symm q) • conductivity p.toReal (g.coeff i q) (v.value i q)

namespace SurfaceNoncriticalPatch

omit [Fintype ι] in
theorem continuousOn_coeff {u : Vp} {U : Set M} (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (i : ι) :
    ContinuousOn (v.coeff g σ i) ((c i).coordinateClosure ∩ (c i).coordinates.symm ⁻¹' U) :=
  ((hσ.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse).mono inter_subset_left).smul
    (continuousOn_conductivity_comp p.toReal ((g.continuousOn i).mono inter_subset_left) (v.continuousOn i)
      (fun x hx => g.posDef i x hx.1) (fun x hx => v.ne_zero i x hx.1 hx.2))

omit [Fintype ι] in
theorem posDef_coeff {u : Vp} {U : Set M} (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (hp : 1 < p.toReal) (g : SurfaceMetricInCharts c)
    (σ : M → ℝ) (hσ : ∀ x, 0 < σ x) (i : ι) (q : ChartPlane)
    (hq : q ∈ (c i).coordinateClosure) (hqU : (c i).coordinates.symm q ∈ U) :
    (v.coeff g σ i q).PosDef :=
  (conductivity_posDef hp (g.posDef i q hq) (v.ne_zero i q hq hqU)).smul (hσ _)

omit [Fintype ι] in
theorem continuousOn_inv_coeff {u : Vp} {U : Set M}
    (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (hp : 1 < p.toReal) (g : SurfaceMetricInCharts c)
    (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x) (i : ι) :
    ContinuousOn (fun q => (v.coeff g σ i q)⁻¹)
      ((c i).coordinateClosure ∩ (c i).coordinates.symm ⁻¹' U) := by
  intro q hq
  let A := v.coeff g σ i
  have hA : (A q).PosDef := v.posDef_coeff hp g σ hσpos i q hq.1 hq.2
  have hI : ContinuousAt Inv.inv (A q) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hA.det_pos.ne'
  exact hI.comp_continuousWithinAt (v.continuousOn_coeff g σ hσ i q hq)

end SurfaceNoncriticalPatch

variable (hc)

omit [Fintype ι] in
include hc in
set_option maxHeartbeats 2300000 in
/-- Assembling a compact Cartesian rectangle trial gives C¹ regularity and
keeps its support in the designated noncritical rectangle patch. -/
theorem surfaceRectangleTest_c1_support_patch
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) {U : Set M}
    (hU : MapsTo ((c j).coordinates.symm ∘ chartProductCoordinates.symm) r.closedPositive U)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ r.ambient) :
    let f := surfaceRectangleTest (c := c) j φ
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f ∧ tsupport f ⊆ (c j).source ∩ U := by
  intro f
  let d := c j
  let e := chartProductCoordinates
  let ψ := φ ∘ e
  have hψ := hφ.comp e.contDiff
  have hψs : tsupport ψ ⊆ ball d.center.val d.radius := by
    intro q hq
    have hz : e q ∈ r.ambient := hs (tsupport_comp_subset_preimage φ e.continuous hq)
    have h := r.inverse_maps_ambient hz
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  obtain ⟨hf, hfs⟩ := d.contMDiffOne_subordinate_ambientCutoff (hc j) hψ hψs
  refine ⟨hf, fun x hx => ⟨hfs hx, ?_⟩⟩
  have hdx : x ∈ d.source := hfs hx
  have hdx' : x ∈ d.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using d.source_subset hdx
  have hzS : e (d.coordinates x) ∈ tsupport φ := by
    by_contra hz
    have hxO := d.isOpen_source.mem_nhds hdx
    have hcont : ContinuousAt d.coordinates x :=
      d.chart.continuousOn_extend.continuousAt (mem_of_superset hxO (fun _ h => by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using d.source_subset h))
    have hφ0 := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto (e.continuous.continuousAt.comp hcont)
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [hφ0, hxO] with y hy hy'
    rw [show f y = φ (e (d.coordinates y)) from indicator_of_mem hy' _]
    exact hy
  have hz := hs hzS
  have hn : 0 ≤ (e (d.coordinates x)).1 := (d.chart x).property
  have hP : e (d.coordinates x) ∈ r.closedPositive :=
    ⟨⟨hn, hz.1.2.le⟩, Ioo_subset_Icc_self hz.2⟩
  have h := hU hP
  change d.coordinates.symm (e.symm (e (d.coordinates x))) ∈ U at h
  rwa [ContinuousLinearEquiv.symm_apply_apply, d.coordinates.left_inv hdx'] at h

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceRectangleTest_c1_support_patch
#print axioms PLaplaceGenus.SurfaceNoncriticalPatch.continuousOn_coeff
#print axioms PLaplaceGenus.SurfaceNoncriticalPatch.posDef_coeff
