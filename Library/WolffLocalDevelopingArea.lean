import SurfaceDevelopingChartMeasure
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The physical interior of a reference surface chart as an open partial
homeomorphism into the full Euclidean plane. -/
def referenceInteriorBranch (C : RelativelyCompactSurfaceChart M)
    (hC : C.chart ∈ atlas (EuclideanHalfSpace 2) M) : OpenPartialHomeomorph M E where
  toFun := C.coordinates
  invFun := C.coordinates.symm
  source := C.source ∩ (𝓡∂ 2).interior M
  target := C.domain
  map_source' x hx := ((C.coordinateInteriorHomeomorph hC).symm ⟨x, hx⟩).property
  map_target' q hq := ((C.coordinateInteriorHomeomorph hC) ⟨q, hq⟩).property
  left_inv' x hx := congrArg Subtype.val ((C.coordinateInteriorHomeomorph hC).apply_symm_apply ⟨x, hx⟩)
  right_inv' q hq := congrArg Subtype.val ((C.coordinateInteriorHomeomorph hC).symm_apply_apply ⟨q, hq⟩)
  open_source := C.isOpen_source.inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
  open_target := C.domain.isOpen
  continuousOn_toFun := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h :
        Continuous ((Subtype.val : ↥(C.domain : Set E) → E) ∘
          (C.coordinateInteriorHomeomorph hC).symm) :=
      continuous_subtype_val.comp (C.coordinateInteriorHomeomorph hC).symm.continuous
    exact h
  continuousOn_invFun := continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp (C.coordinateInteriorHomeomorph hC).continuous)

variable {ι : Type*} [Fintype ι] [MeasurableSpace M] [BorelSpace M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

include hc horient hκ hImm hρ in
/-- A developing coordinate branch carries Lebesgue area to the actual
adapted area of its physical sheet. -/
theorem map_localDevelopingBranch_eq_adaptedArea (j : ι) (e : OpenPartialHomeomorph E E)
    (hS : e.source ⊆ (c j).domain) (he : EqOn e (κ ∘ (c j).coordinates.symm) e.source) :
    Measure.map ((c j).coordinates.symm ∘ e.symm) ((volume : Measure E).restrict e.target) =
      (surfaceDevelopingAreaMeasure c κ ρ).restrict ((c j).coordinates.symm '' e.source) := by
  classical
  let C := c j
  let F := κ ∘ C.coordinates.symm
  let μ := (volume : Measure E).restrict e.source
  let ν := μ.withDensity (surfaceDevelopingBareChartDensity c κ j)
  have hF : ContDiffOn ℝ ∞ F C.coordinateClosure :=
    DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff (fun _ : Unit => C)
      (fun _ => hc j) hκ ()
  have hD (q : E) (hq : q ∈ e.source) : HasFDerivWithinAt e (fderiv ℝ F q) e.source q := by
    have hA := ((hF.mono (C.domain_subset_coordinateClosure (hc j)) q (hS hq)).contDiffAt
      (C.domain.isOpen.mem_nhds (hS hq))).differentiableAt (by simp)
    exact hA.hasFDerivAt.hasFDerivWithinAt.congr (fun y hy => he hy) (he hq)
  have hDens : ν = μ.withDensity (fun y => ENNReal.ofReal |(fderiv ℝ F y).det|) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem e.open_source.measurableSet] with y hy
    rw [surfaceDevelopingBareChartDensity, piecewise_eq_of_mem _ _ _ (hS hy), surfaceDevelopingAreaDensity,
      surfaceDevelopingJacobian_eq_fderiv κ hκ C (hc j) (hS hy)]
    rw [euclideanJacobian, LinearMap.det_toMatrix]
  have hMap : Measure.map e ν = (volume : Measure E).restrict e.target := by
    rw [hDens, ← e.image_source_eq_target]
    exact map_withDensity_abs_det_fderiv_eq_addHaar volume e.open_source.measurableSet.nullMeasurableSet
      hD e.injOn
  have hE : AEMeasurable e μ := e.continuousOn.aemeasurable e.open_source.measurableSet
  have hE' : AEMeasurable e ν := hE.mono_ac (withDensity_absolutelyContinuous _ _)
  have hInv : AEMeasurable e.symm (Measure.map e ν) := by
    rw [hMap]
    exact e.continuousOn_invFun.aemeasurable e.open_target.measurableSet
  have hBack : Measure.map e.symm ((volume : Measure E).restrict e.target) = ν := by
    rw [← hMap, hInv.map_map_of_aemeasurable hE']
    calc
      _ = Measure.map id ν := by
        apply Measure.map_congr
        apply (withDensity_absolutelyContinuous _ _).ae_eq
        filter_upwards [ae_restrict_mem e.open_source.measurableSet] with q hq
        exact e.left_inv hq
      _ = _ := Measure.map_id
  have hC : AEMeasurable C.coordinates.symm ν :=
    ((C.continuousOn_coordinateClosure_inverse.mono
      (hS.trans (C.domain_subset_coordinateClosure (hc j)))).aemeasurable e.open_source.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hInv' : AEMeasurable e.symm ((volume : Measure E).restrict e.target) :=
    e.continuousOn_invFun.aemeasurable e.open_target.measurableSet
  have hC' : AEMeasurable C.coordinates.symm
      (Measure.map e.symm ((volume : Measure E).restrict e.target)) :=
    hBack.symm ▸ hC
  calc
    _ = Measure.map C.coordinates.symm (Measure.map e.symm ((volume : Measure E).restrict e.target)) :=
      (hC'.map_map_of_aemeasurable hInv').symm
    _ = _ := by
      rw [hBack]
      exact (surfaceDevelopingAreaMeasure_restrict_chartImage c hc horient κ hκ hImm ρ hρ
        j e.open_source.measurableSet hS).symm

#print axioms map_localDevelopingBranch_eq_adaptedArea
end PLaplaceGenus.Wolff
