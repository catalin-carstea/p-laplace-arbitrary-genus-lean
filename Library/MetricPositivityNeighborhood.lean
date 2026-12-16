import MetricRankOne
import PositiveBilinearLocus

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceExtension

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The region where a smooth bilinear tangent section is positive
definite is open. -/
theorem isOpen_positiveTangentFormLocus {Q : ∀ x : X, BilinearFiber I x}
    (hQ : ContMDiff I (I.prod 𝓘(ℝ, BilinearModel E)) ∞
      (fun y ↦ TotalSpace.mk' (BilinearModel E) y (Q y))) :
    IsOpen {x : X | ∀ v : TangentSpace I x, v ≠ 0 → 0 < Q x v v} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let e := trivializationAt E (TangentSpace I) x
  let eQ := trivializationAt (BilinearModel E) (BilinearFiber I : X → Type _) x
  let S := e.baseSet
  have hS : IsOpen S := e.open_baseSet
  have hxS : x ∈ S := FiberBundle.mem_baseSet_trivializationAt' x
  have hbase : eQ.baseSet = S := by simp [eQ, S, e]
  let A (y : X) : BilinearModel E := (eQ (TotalSpace.mk' (BilinearModel E) y (Q y))).2
  have hAc : ContinuousOn A S := by
    let q (y : X) := TotalSpace.mk' (BilinearModel E) y (Q y)
    have hq : Continuous q := hQ.continuous
    have hmaps : MapsTo q S eQ.source := by
      intro y hy
      apply eQ.mem_source.mpr
      change y ∈ eQ.baseSet
      rwa [hbase]
    exact continuous_snd.comp_continuousOn (eQ.continuousOn.comp hq.continuousOn hmaps)
  let K : Set S := {y | ∀ v : E, v ≠ 0 → 0 < A y.val v v}
  have hK : IsOpen K := isOpen_positiveBilinearLocus _ (continuousOn_iff_continuous_domRestrict.mp hAc)
  have hKeq (y : S) : y ∈ K ↔ ∀ v : TangentSpace I y.val, v ≠ 0 → 0 < Q y.val v v := by
    let L := e.continuousLinearEquivAt ℝ y.val y.property
    have hA (v w : E) : A y.val v w = Q y.val (L.symm v) (L.symm w) := by
      rw [show A y.val v w = _ from bilinearTrivialization_apply Q y.property v w]
      rw [Trivialization.symm_continuousLinearEquivAt_eq _ y.property]
    constructor
    · intro h v hv
      have hv' : L v ≠ 0 := fun h0 ↦ hv (L.injective (h0.trans L.map_zero.symm))
      have hp := h (L v) hv'
      simpa only [hA, L.symm_apply_apply] using hp
    · intro h v hv
      have hv' : L.symm v ≠ 0 := fun h0 ↦ hv (L.symm.injective (h0.trans L.symm.map_zero.symm))
      change 0 < A y.val v v
      rw [hA]
      exact h (L.symm v) hv'
  have hsub : Subtype.val '' K ⊆ {z : X | ∀ v : TangentSpace I z, v ≠ 0 → 0 < Q z v v} := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hKeq y).mp hy
  exact mem_of_superset ((hS.isOpenMap_subtype_val _ hK).mem_nhds
    ⟨⟨x, hxS⟩, (hKeq ⟨x, hxS⟩).mpr hx, rfl⟩) hsub

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.isOpen_positiveTangentFormLocus
