/-
The smoothness argument for boundary chart transitions is adapted from Tau Ceti.
Copyright (c) 2026 The Tau Ceti contributors.
Licensed under Apache 2.0. See the license in the pinned Tau Ceti source.
-/
module

public import MathlibOnly.Boundary
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

@[expose] public noncomputable section

open Set
open scoped ContDiff Manifold PLaplaceGenus.MathlibOnly

namespace PLaplaceGenus.MathlibOnly

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  {k : WithTop ℕ∞}

namespace EuclideanHalfSpace

theorem modelWithCornersEuclideanHalfSpace_symm_boundaryParam (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (𝓡∂ (n + 1)).symm (euclideanHalfSpaceBoundaryParam n z) = boundaryParam n z :=
  (𝓡∂ (n + 1)).left_inv (boundaryParam n z)

theorem boundaryParam_mem_range (z : EuclideanSpace ℝ (Fin n)) :
    euclideanHalfSpaceBoundaryParam n z ∈ range (𝓡∂ (n + 1)) :=
  mem_range_self (boundaryParam n z)

end EuclideanHalfSpace

variable (M) in
theorem boundaryChartedSpace_atlas :
    atlas (EuclideanSpace ℝ (Fin n)) ↥((𝓡∂ (n + 1)).boundary M) =
      range (chartAt (EuclideanSpace ℝ (Fin n)) (M := ↥((𝓡∂ (n + 1)).boundary M))) := by
  with_unfolding_all rfl

variable (M) in
theorem boundaryChartedSpace_chartAt_source (p : ↥((𝓡∂ (n + 1)).boundary M)) :
    (chartAt (EuclideanSpace ℝ (Fin n)) p).source =
      Subtype.val ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) (p : M)).source := by
  with_unfolding_all rfl

variable (M) in
theorem boundaryChartedSpace_chartAt_target (p : ↥((𝓡∂ (n + 1)).boundary M)) :
    (chartAt (EuclideanSpace ℝ (Fin n)) p).target =
      EuclideanHalfSpace.boundaryParam n ⁻¹'
        (chartAt (EuclideanHalfSpace (n + 1)) (p : M)).target := by
  with_unfolding_all rfl

theorem boundaryChartedSpace_chartAt_apply (p q : ↥((𝓡∂ (n + 1)).boundary M)) :
    chartAt (EuclideanSpace ℝ (Fin n)) p q =
      EuclideanHalfSpace.boundaryProj n (chartAt (EuclideanHalfSpace (n + 1)) (p : M) (q : M)) := by
  with_unfolding_all rfl

variable (M) in
theorem boundaryChartedSpace_chartAt_symm_apply (p : ↥((𝓡∂ (n + 1)).boundary M))
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : EuclideanHalfSpace.boundaryParam n z ∈
      (chartAt (EuclideanHalfSpace (n + 1)) (p : M)).target) :
    (((chartAt (EuclideanSpace ℝ (Fin n)) p).symm z : ↥((𝓡∂ (n + 1)).boundary M)) : M) =
      (chartAt (EuclideanHalfSpace (n + 1)) (p : M)).symm
        (EuclideanHalfSpace.boundaryParam n z) := by
  classical
  unfold chartAt
  unfold boundaryChartedSpace boundaryChart sliceChart
  change (Subtype.val (dite (EuclideanHalfSpace.boundaryParam n z ∈
    (chartAt (EuclideanHalfSpace (n + 1)) (p : M)).target) _ _ :
    ↥((𝓡∂ (n + 1)).boundary M))) = _
  rw [dite_eq_left hz]

section Transition

variable (p q : ↥((𝓡∂ (n + 1)).boundary M))

variable (M) in
/-- The parametrization of the coordinate hyperplane carries the source of the transition map
between the preferred boundary charts at `p` and `q` into the domain of the ambient transition map
between the preferred charts at `p` and `q`, read in the model vector space. -/
theorem mapsTo_boundaryParam_boundaryChartedSpace_chartAt_symm_trans :
    MapsTo (euclideanHalfSpaceBoundaryParam n)
      ((chartAt (EuclideanSpace ℝ (Fin n)) p).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin n)) q).source
      ((𝓡∂ (n + 1)).symm ⁻¹' ((chartAt (EuclideanHalfSpace (n + 1)) (p : M)).symm ≫ₕ
        chartAt (EuclideanHalfSpace (n + 1)) (q : M)).source ∩ range (𝓡∂ (n + 1))) := by
  intro z hz
  have h₁ : EuclideanHalfSpace.boundaryParam n z ∈
      (chartAt (EuclideanHalfSpace (n + 1)) (p : M)).target := by
    have h := hz.1
    rwa [OpenPartialHomeomorph.symm_symm, boundaryChartedSpace_chartAt_target M p] at h
  have h₂ := hz.2
  rw [OpenPartialHomeomorph.symm_symm, mem_preimage, boundaryChartedSpace_chartAt_source M q,
    mem_preimage, boundaryChartedSpace_chartAt_symm_apply M p h₁] at h₂
  refine ⟨?_, EuclideanHalfSpace.boundaryParam_mem_range z⟩
  rw [mem_preimage, EuclideanHalfSpace.modelWithCornersEuclideanHalfSpace_symm_boundaryParam]
  exact ⟨h₁, h₂⟩

variable (M) in
/-- On its source, the transition map between the preferred boundary charts at `p` and `q` is the
ambient transition map between the preferred charts at `p` and `q`, read in the model vector space
and conjugated by the linear parametrization of the coordinate hyperplane and the linear deletion
of the zeroth coordinate. Any regularity class stable under composition with linear maps therefore
passes from the ambient transition maps to the boundary ones. -/
theorem eqOn_boundaryChartedSpace_chartAt_symm_trans :
    EqOn ((chartAt (EuclideanSpace ℝ (Fin n)) p).symm ≫ₕ chartAt (EuclideanSpace ℝ (Fin n)) q)
      (euclideanHalfSpaceBoundaryProj n ∘
        ((𝓡∂ (n + 1)) ∘ ((chartAt (EuclideanHalfSpace (n + 1)) (p : M)).symm ≫ₕ
          chartAt (EuclideanHalfSpace (n + 1)) (q : M)) ∘ (𝓡∂ (n + 1)).symm) ∘
        euclideanHalfSpaceBoundaryParam n)
      ((chartAt (EuclideanSpace ℝ (Fin n)) p).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin n)) q).source := by
  intro z hz
  have h₁ : EuclideanHalfSpace.boundaryParam n z ∈
      (chartAt (EuclideanHalfSpace (n + 1)) (p : M)).target := by
    have h := hz.1
    rwa [OpenPartialHomeomorph.symm_symm, boundaryChartedSpace_chartAt_target M p] at h
  simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans,
    boundaryChartedSpace_chartAt_apply,
    EuclideanHalfSpace.modelWithCornersEuclideanHalfSpace_symm_boundaryParam,
    EuclideanHalfSpace.boundaryProj_coe]
  rw [boundaryChartedSpace_chartAt_symm_apply M p h₁, modelWithCornersEuclideanHalfSpace_toFun]

end Transition

variable [IsManifold (𝓡∂ (n + 1)) k M]

/-- The transition map between two preferred boundary charts is `C^k`: read through the
parametrization of the coordinate hyperplane it is the ambient transition map, restricted to that
hyperplane. -/
private theorem contDiffOn_boundaryChartedSpace_chartAt_symm_trans
    (p q : ↥((𝓡∂ (n + 1)).boundary M)) :
    ContDiffOn ℝ k
      ((chartAt (EuclideanSpace ℝ (Fin n)) p).symm ≫ₕ chartAt (EuclideanSpace ℝ (Fin n)) q)
      ((chartAt (EuclideanSpace ℝ (Fin n)) p).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin n)) q).source := by
  have hg : (chartAt (EuclideanHalfSpace (n + 1)) (p : M)).symm ≫ₕ
      chartAt (EuclideanHalfSpace (n + 1)) (q : M) ∈ contDiffGroupoid k (𝓡∂ (n + 1)) :=
    StructureGroupoid.compatible _ (chart_mem_atlas _ (p : M)) (chart_mem_atlas _ (q : M))
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hg
  exact ((euclideanHalfSpaceBoundaryProj n).contDiff.comp_contDiffOn
    (hg.1.comp (euclideanHalfSpaceBoundaryParam n).contDiff.contDiffOn
      (mapsTo_boundaryParam_boundaryChartedSpace_chartAt_symm_trans M p q))).congr
    (eqOn_boundaryChartedSpace_chartAt_symm_trans M p q)

variable (M) in
/-- **The boundary of a `C^k` manifold with boundary is a `C^k` manifold** of dimension one less:
the transition maps between the boundary charts are `C^k`. -/
theorem isManifold_boundarySlice :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k ↥((𝓡∂ (n + 1)).boundary M) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k
    ↥((𝓡∂ (n + 1)).boundary M) ?_
  rw [boundaryChartedSpace_atlas]
  rintro f₁ f₂ ⟨p, rfl⟩ ⟨q, rfl⟩
  simpa using contDiffOn_boundaryChartedSpace_chartAt_symm_trans p q

end PLaplaceGenus.MathlibOnly
