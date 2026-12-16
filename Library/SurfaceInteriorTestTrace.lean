import SurfaceSupportedTrace
import SurfaceBoundarySpace
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal
set_option synthInstance.maxHeartbeats 120000

namespace PLaplaceGenus
namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
variable {ι : Type*} [Fintype ι] (c : ι → RelativelyCompactSurfaceChart M)
variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
variable (hpTop : p ≠ ⊤)

/-- A compatible chart section represented by one smooth, compactly supported function
whose topological support lies in the manifold interior. -/
def IsSmoothInteriorSection
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) : Prop :=
  ∃ f : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ (𝓡∂ 2).interior M ∧
    ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      f ∘ (c i).coordinates.symm

set_option maxHeartbeats 2000000 in
/-- Smooth interior test sections form a real submodule. -/
def smoothInteriorSubmodule :
    Submodule ℝ ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) where
  carrier := {u | IsSmoothInteriorSection c hc horient hpTop u}
  zero_mem' := by
    refine ⟨0, contMDiff_const, by change IsCompact (tsupport (0 : M → ℝ)); rw [tsupport_zero]; exact isCompact_empty, by simp, ?_⟩
    intro i
    change ((W1p.value (0 : W1p volume (c i).domain p)) : ChartPlane → ℝ) =ᵐ[_] 0
    rw [← W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ p _
  add_mem' := by
    intro u v hu hv
    obtain ⟨f, hf, hfc, hfs, hfu⟩ := hu
    obtain ⟨g, hg, hgc, hgs, hgv⟩ := hv
    refine ⟨f + g, hf.add hg, hfc.add hgc, (tsupport_add f g).trans (union_subset hfs hgs), ?_⟩
    intro i
    change ((W1p.value (u.1 i + v.1 i)) : ChartPlane → ℝ) =ᵐ[_] (f + g) ∘ (c i).coordinates.symm
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    filter_upwards [Lp.coeFn_add (W1p.value (u.1 i)) (W1p.value (v.1 i)), hfu i, hgv i]
      with q hsum huq hvq
    simpa only [Pi.add_apply, Function.comp_apply, huq, hvq] using hsum
  smul_mem' := by
    intro a u hu
    obtain ⟨f, hf, hfc, hfs, hfu⟩ := hu
    refine ⟨a • f, ?_, ?_, ?_, ?_⟩
    · exact (contMDiff_const (c := a)).mul hf
    · exact HasCompactSupport.smul_left (f := fun _ => a) hfc
    · exact (tsupport_smul_subset_right (fun _ => a) f).trans hfs
    · intro i
      change ((W1p.value (a • u.1 i)) : ChartPlane → ℝ) =ᵐ[_] (a • f) ∘ (c i).coordinates.symm
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      filter_upwards [Lp.coeFn_smul a (W1p.value (u.1 i)), hfu i] with q hsmul huq
      simpa only [Pi.smul_apply, Function.comp_apply, huq] using hsmul

omit [Fintype ι] in
@[simp]
theorem mem_smoothInteriorSubmodule
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :
    u ∈ smoothInteriorSubmodule c hc horient hpTop ↔
      IsSmoothInteriorSection c hc horient hpTop u := Iff.rfl

/-- The Sobolev closure of the smooth interior test sections. -/
noncomputable def smoothInteriorClosure :
    Submodule ℝ ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :=
  letI : ContinuousAdd ↥((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :=
    (Submodule.isTopologicalAddGroup ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)).toContinuousAdd
  (smoothInteriorSubmodule c hc horient hpTop).topologicalClosure

omit [Fintype ι] in
theorem coe_smoothInteriorClosure :
    (smoothInteriorClosure c hc horient hpTop :
      Set ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)) =
      closure {u | IsSmoothInteriorSection c hc horient hpTop u} := rfl

omit [T2Space M] in
private theorem innerBoundaryWindow_subset_boundaryPatch_compl_tsupport
    (d : RelativelyCompactSurfaceChart M) (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {f : M → ℝ} (hf : tsupport f ⊆ (𝓡∂ 2).interior M) :
    d.innerBoundaryWindow ⊆ d.boundaryPatch (d.innerSource ∩ (tsupport f)ᶜ) := by
  rintro y ⟨x, hx, hxy⟩
  have hxB : (𝓡∂ 2).IsBoundaryPoint x := by
    rw [surfaceBoundaryPoint_iff_chart_zero hd (d.mem_innerSource_iff.1 hx).1, hxy]
    simp [surfaceBoundaryModelPoint, surfaceBoundaryLine]
  refine ⟨x, ⟨hx, ?_⟩, hxy⟩
  intro hxs
  exact (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 (hf hxs)) hxB

set_option maxHeartbeats 2000000 in
/-- Every smooth interior test section has zero surface boundary trace. -/
theorem surfaceBoundaryTraceL_eq_zero_of_isSmoothInteriorSection (hp : 1 < p)
    {u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop}
    (hu : IsSmoothInteriorSection c hc horient hpTop u) :
    surfaceBoundaryTraceL c hc horient hp hpTop u = 0 := by
  obtain ⟨f, _, _, hsupp, hvalue⟩ := hu
  apply boundaryTraceCoordinatesL_injective (p := p) c hc
  rw [map_zero]
  funext i
  let d := c i
  have hzero : ∀ᵐ q ∂(volume.restrict (d.domain : Set ChartPlane)),
      d.coordinates.symm q ∈ d.innerSource ∩ (tsupport f)ᶜ → W1p.value (u.1 i) q = 0 := by
    filter_upwards [hvalue i] with q hq hx
    exact hq.trans (image_eq_zero_of_notMem_tsupport (f := f) hx.2)
  have hlocal := chartFractionalTraceL_zero_on_patch d (hc i)
    (d.isOpen_innerSource.inter (isClosed_tsupport f).isOpen_compl) inter_subset_left
    hp hpTop (u.1 i) hzero
  have hwin := ae_mono (Measure.restrict_mono_set volume
    (innerBoundaryWindow_subset_boundaryPatch_compl_tsupport d (hc i) hsupp)) hlocal
  apply Lp.ext
  exact ((coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop u i).trans hwin).trans
    (Lp.coeFn_zero ℝ p _).symm

set_option maxHeartbeats 2000000 in
/-- The closure of the smooth interior test sections is contained in the trace kernel. -/
theorem closure_isSmoothInteriorSection_subset_ker_surfaceBoundaryTraceL (hp : 1 < p) :
    closure {u | IsSmoothInteriorSection c hc horient hpTop u} ⊆
      (surfaceBoundaryTraceL c hc horient hp hpTop).ker := by
  apply closure_minimal _ (surfaceBoundaryTraceL c hc horient hp hpTop).isClosed_ker
  intro u hu
  exact surfaceBoundaryTraceL_eq_zero_of_isSmoothInteriorSection c hc horient hpTop hp hu

end RelativelyCompactSurfaceChart
end PLaplaceGenus
