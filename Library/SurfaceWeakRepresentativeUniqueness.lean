import SurfaceCoordinateClosure
import SurfaceHolderApproximationGeometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The compatible weak section determines every value of a continuous
representative, including the physical boundary. -/
theorem continuousSurface_eq_of_chartAE
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    {F G : M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hAE : ∀ i, F ∘ (c i).coordinates.symm =ᵐ[volume.restrict ((c i).domain : Set E)]
      G ∘ (c i).coordinates.symm) :
    F = G := by
  funext x
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover.symm ▸ mem_univ x)
  let q := (c i).coordinates x
  have hq : q ∈ (c i).coordinateClosure :=
    ⟨x,subset_closure ((c i).innerSource_subset_source hi),rfl⟩
  have hInv : (c i).coordinates.symm q = x :=
    (c i).coordinates.left_inv (by
      simpa only [coordinates,OpenPartialHomeomorph.extend_source] using
        (c i).source_subset ((c i).innerSource_subset_source hi))
  have hDom : ((c i).domain : Set E) ⊆ (c i).coordinateClosure :=
    (c i).domain_subset_coordinateClosure (hc i)
  have hCont : ContinuousOn (c i).coordinates.symm (c i).coordinateClosure :=
    (c i).chart.continuousOn_extend_symm.mono (c i).coordinateClosure_subset_extendedTarget
  have hFc := hF.continuousOn.comp hCont (mapsTo_univ _ _)
  have hGc := hG.continuousOn.comp hCont (mapsTo_univ _ _)
  have hInterior : EqOn (F ∘ (c i).coordinates.symm) (G ∘ (c i).coordinates.symm) (c i).domain :=
    Measure.eqOn_open_of_ae_eq (hAE i)
      (c i).domain.isOpen (hFc.mono hDom) (hGc.mono hDom)
  have hClosure : (c i).coordinateClosure ⊆ closure ((c i).domain : Set E) := by
    rw [(c i).coordinateClosure_eq_closure_domain (hc i)]
  simpa only [Function.comp_apply,hInv] using
    hInterior.of_subset_closure hFc hGc hDom hClosure hq

end PLaplaceGenus

#print axioms PLaplaceGenus.continuousSurface_eq_of_chartAE
