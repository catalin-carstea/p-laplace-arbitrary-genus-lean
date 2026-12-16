import Proof.Glue.G17Statement
import TauCeti.Geometry.Manifold.Orientation.Atlas

/-!
# Theorem 1.7: the orientation determined by the reference charts

The reference charts `c i` of Theorem 1.7 lie in the atlas, cover `M` (`hcover`) and have
coordinate changes of positive Jacobian on their whole overlap (`horient`).  They therefore form an
oriented atlas in the sense of `TauCeti.IsOrientedAtlas`, which determines an actual orientation of
`M` (also at boundary points), `Orientation17.ofCharts`.  This removes the orientation hypothesis
`o` of the conditional assembly.
-/

noncomputable section

open Set Function TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus.Orientation17

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

omit [IsManifold HS ∞ M] in
/-- A positive within-source Jacobian of the extended coordinate change is orientation
preservation of the coordinate change on the model space. -/
theorem orientationPreservingOn_of_extendCoordChange
    {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas HS ∞ M) (he' : e' ∈ IsManifold.maximalAtlas HS ∞ M)
    (hpos : ∀ q ∈ ((HS).extendCoordChange e e').source,
      0 < (fderivWithin ℝ ((HS).extendCoordChange e e')
        ((HS).extendCoordChange e e').source q).det) :
    OrientationPreservingOn HS (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  rw [orientationPreservingOn_iff]
  intro x hx
  let φ := (HS).extendCoordChange e e'
  have hq : HS x ∈ φ.source := by
    rw [ModelWithCorners.extendCoordChange_source]
    exact mem_image_of_mem _ hx
  have hfun : ((HS) ∘ (e.symm ≫ₕ e') ∘ (HS).symm) = (φ : _ → _) := rfl
  rw [hfun]
  have hN := (HS).extendCoordChange_source_mem_nhdsWithin hq
  have hU := (HS).uniqueDiffOn _ (mem_range_self x)
  have hD := ((HS).contDiffOn_extendCoordChange he he' (HS x) hq).differentiableWithinAt
    (by simp)
  have hEq := fderivWithin_of_mem_nhdsWithin hN hU hD
  refine ⟨hD.mono_of_mem_nhdsWithin hN, ?_⟩
  rw [hEq]
  exact hpos _ hq

variable {ι : Type}

/-- The reference charts form an oriented atlas. -/
theorem isOrientedAtlas_ofCharts
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) :
    IsOrientedAtlas HS ∞ (range fun i => (c i).chart) where
  subset_maximalAtlas := by
    rintro _ ⟨i, rfl⟩
    exact IsManifold.subset_maximalAtlas (hc i)
  exists_mem_source x := by
    have hx : x ∈ ⋃ i, (c i).innerSource := hcover ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨(c i).chart, mem_range_self i,
      (c i).source_subset ((c i).innerSource_subset_source hi)⟩
  symm_trans_mem := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    have hmax : ∀ k, (c k).chart ∈ IsManifold.maximalAtlas HS ∞ M :=
      fun k => IsManifold.subset_maximalAtlas (hc k)
    rw [mem_orientationPreservingGroupoid_iff]
    refine ⟨orientationPreservingOn_of_extendCoordChange (hmax i) (hmax j) (horient i j), ?_⟩
    have h2 : ((c i).chart.symm ≫ₕ (c j).chart).symm = (c j).chart.symm ≫ₕ (c i).chart := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    rw [← OpenPartialHomeomorph.symm_source, h2]
    exact orientationPreservingOn_of_extendCoordChange (hmax j) (hmax i) (horient j i)

/-- The orientation of `M` determined by the reference charts (model orientation: the standard
orientation of `ℝ²`). -/
def ofCharts
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) :
    Manifold.Orientation HS M (Fin 2) :=
  (isOrientedAtlas_ofCharts c hc horient hcover).orientation
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp)

end PLaplaceGenus.Orientation17
