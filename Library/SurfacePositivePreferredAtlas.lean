import SurfaceDevelopingOrientedAtlas

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓡 2

variable {M : Type*} [TopologicalSpace M] [oldCharts : ChartedSpace H M] [IsManifold HS ∞ M]

/-- An immersive developing map permits a choice of positive preferred
half-plane charts from the original maximal smooth atlas. -/
theorem exists_surfacePositivePreferredAtlas_of_developing (κ : M → E)
    (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x)) :
    let oldAtlas := IsManifold.maximalAtlas HS ∞ M
    ∃ charts : ChartedSpace H M, letI := charts
      IsManifold HS ∞ M ∧ atlas H M ⊆ oldAtlas ∧ IsManifold.maximalAtlas HS ∞ M = oldAtlas ∧
      ∀ x q, q ∈ (extChartAt HS x).target →
        0 < (fderivWithin ℝ (κ ∘ (extChartAt HS x).symm) (extChartAt HS x).target q).det := by
  intro oldAtlas
  choose e he hx hDet using exists_surfaceDeveloping_pos_chart κ hκ hImm
  let charts : ChartedSpace H M :=
    { atlas := range e
      chartAt := e
      mem_chart_source := hx
      chart_mem_atlas := fun x => mem_range_self x }
  have hIsManifold : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M _ charts := by
    refine @IsManifold.mk ℝ _ _ _ _ _ _ HS ∞ M _ charts ?_
    refine @HasGroupoid.mk _ _ M _ charts _ ?_
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact @IsManifold.compatible_of_mem_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ oldCharts
      (e x) (e y) (he x) (he y)
  let newAtlas := @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ charts
  have hOldToNew : oldAtlas ⊆ newAtlas := by
    intro f hf
    change ∀ q ∈ range e, f.symm.trans q ∈ contDiffGroupoid ∞ HS ∧
      q.symm.trans f ∈ contDiffGroupoid ∞ HS
    rintro _ ⟨x,rfl⟩
    exact ⟨@IsManifold.compatible_of_mem_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ oldCharts f (e x) hf (he x),
      @IsManifold.compatible_of_mem_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ oldCharts (e x) f (he x) hf⟩
  have hNewToOld : newAtlas ⊆ oldAtlas := by
    intro f hf
    change ∀ q ∈ @atlas H _ M _ oldCharts, f.symm.trans q ∈ contDiffGroupoid ∞ HS ∧
      q.symm.trans f ∈ contDiffGroupoid ∞ HS
    intro q hq
    have hqOld := @IsManifold.subset_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ oldCharts _ q hq
    have hq' := hOldToNew hqOld
    exact ⟨@IsManifold.compatible_of_mem_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ charts f q hf hq',
      @IsManifold.compatible_of_mem_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ charts q f hq' hf⟩
  refine ⟨charts,hIsManifold,?_,Subset.antisymm hNewToOld hOldToNew,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact he x
  · exact hDet

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfacePositivePreferredAtlas_of_developing
