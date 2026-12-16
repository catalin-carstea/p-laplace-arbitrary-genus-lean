import SurfaceOrientedPreferredPresentation

/-!
# Positive preferred presentation whose atlas is the whole maximal atlas

Variants of `exists_surfacePositivePreferredAtlas_of_developing` (SurfacePositivePreferredAtlas) and
`exists_orientedPositivePreferredPresentation` (SurfaceOrientedPreferredPresentation): the new
`ChartedSpace` keeps the positive preferred charts `chartAt`, but its `atlas` is the original
maximal atlas.  Hence every chart of the original instance (in particular every reference chart
`c i`) belongs to the atlas of the new instance, so the families of `theorem_1_7` can be used
verbatim in the new instance.
-/

noncomputable section

open Function Set TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus.Presentation17

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓡 2

section Atlas

variable {M : Type*} [TopologicalSpace M] [oldCharts : ChartedSpace H M] [IsManifold HS ∞ M]

/-- Positive preferred charts, with the original maximal atlas as atlas. -/
theorem exists_surfacePositivePreferredMaxAtlas_of_developing (κ : M → E)
    (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x)) :
    let oldAtlas := IsManifold.maximalAtlas HS ∞ M
    ∃ charts : ChartedSpace H M, letI := charts
      IsManifold HS ∞ M ∧ atlas H M = oldAtlas ∧ IsManifold.maximalAtlas HS ∞ M = oldAtlas ∧
      ∀ x q, q ∈ (extChartAt HS x).target →
        0 < (fderivWithin ℝ (κ ∘ (extChartAt HS x).symm) (extChartAt HS x).target q).det := by
  intro oldAtlas
  choose e he hx hDet using exists_surfaceDeveloping_pos_chart κ hκ hImm
  let charts : ChartedSpace H M :=
    { atlas := oldAtlas
      chartAt := e
      mem_chart_source := hx
      chart_mem_atlas := he }
  have hIsManifold : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M _ charts := by
    refine @IsManifold.mk ℝ _ _ _ _ _ _ HS ∞ M _ charts ?_
    refine @HasGroupoid.mk _ _ M _ charts _ ?_
    intro f g hf hg
    exact @IsManifold.compatible_of_mem_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ oldCharts
      f g hf hg
  let newAtlas := @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ charts
  have hOldToNew : oldAtlas ⊆ newAtlas := by
    intro f hf
    change ∀ q ∈ oldAtlas, f.symm.trans q ∈ contDiffGroupoid ∞ HS ∧
      q.symm.trans f ∈ contDiffGroupoid ∞ HS
    intro q hq
    exact ⟨@IsManifold.compatible_of_mem_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ oldCharts f q hf hq,
      @IsManifold.compatible_of_mem_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ oldCharts q f hq hf⟩
  have hNewToOld : newAtlas ⊆ oldAtlas := by
    intro f hf
    change ∀ q ∈ @atlas H _ M _ oldCharts, f.symm.trans q ∈ contDiffGroupoid ∞ HS ∧
      q.symm.trans f ∈ contDiffGroupoid ∞ HS
    intro q hq
    have hqOld := @IsManifold.subset_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ oldCharts _ q hq
    have hq' := hOldToNew hqOld
    exact ⟨@IsManifold.compatible_of_mem_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ charts f q hf hq',
      @IsManifold.compatible_of_mem_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M _ charts q f hq' hf⟩
  exact ⟨charts, hIsManifold, rfl, Subset.antisymm hNewToOld hOldToNew, hDet⟩

end Atlas

section Oriented

variable {M : Type*} [top : TopologicalSpace M]
    [a : ChartedSpace H M] [ha : IsManifold HS ∞ M]

local notation "Max(" cs ")" => @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top cs

set_option maxHeartbeats 4200000 in
/-- `exists_orientedPositivePreferredPresentation` with the atlas of the new presentation equal
to the original maximal atlas, also exporting the positivity of `κ` in the preferred charts. -/
theorem exists_orientedPositivePreferredMaxPresentation
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (o : Manifold.Orientation HS M (Fin 2))
    (hκo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation κ x) :
    ∃ (b : ChartedSpace H M) (hb : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top b),
      Max(a) = Max(b) ∧ @atlas H _ M top b = Max(a) ∧
      letI := b
      letI := hb
      (∀ x q, q ∈ (extChartAt HS x).target →
        0 < (fderivWithin ℝ (κ ∘ (extChartAt HS x).symm) (extChartAt HS x).target q).det) ∧
      ∃ l : Manifold.OrientationLift HS M (Fin 2),
        l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation ∧
        (∀ α (x : (chartAt H α).source), l.sign α x = 1) ∧
        ContMDiff HS IE ∞ κ ∧
        (∀ x, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
          standardDevelopingOrientation κ x) ∧
        let ma : @IsManifold ℝ _ _ _ _ _ _ HS 1 M top a := by
          let _ : ChartedSpace H M := a
          let _ : IsManifold HS ∞ M := ha
          infer_instance
        ∀ x, @Manifold.Orientation.IsOrientationPreservingAt E H M _ _ _ HS top a _
          E H M _ _ _ HS top b _ (Fin 2) _ ma inferInstance o (Manifold.Orientation.mk l) id x := by
  obtain ⟨b,hb,hAtl,hMax,hPreferred⟩ := exists_surfacePositivePreferredMaxAtlas_of_developing κ hκ hImm
  refine ⟨b,hb,hMax.symm,hAtl,?_⟩
  let _ : ChartedSpace H M := b
  let _ : IsManifold HS ∞ M := hb
  have hκ' : ContMDiff HS IE ∞ κ := by
    exact @ContMDiff.comp ℝ _ E _ _ H _ HS M top E _ _ H _ HS M top E _ _ E _ IE E _
      b a inferInstance id ∞ κ hκ (@contMDiff_surfaceAtlasIdentity M top b a hb ha hMax)
  obtain ⟨l,hl,hSign,hOrd⟩ := exists_surfaceOrientationLift_of_positivePreferred κ hκ' hPreferred
  refine ⟨hPreferred,l,hl,hSign,hκ',hOrd,?_⟩
  intro ma x
  exact @surfaceAtlasIdentity_isOrientationPreservingAt M top a b ha hb hMax.symm
    o (Manifold.Orientation.mk l) κ x (hκo x) (hOrd x)

end Oriented

end PLaplaceGenus.Presentation17

#print axioms PLaplaceGenus.Presentation17.exists_surfacePositivePreferredMaxAtlas_of_developing
#print axioms PLaplaceGenus.Presentation17.exists_orientedPositivePreferredMaxPresentation
