import SurfaceJacobianWithinChain

/-!
# Source-side chain rule for one-sided chart Jacobians

At an arbitrary (possibly boundary) point, the one-sided reading of `Φ` from chart `i`
is the transition from `i` to `i'` followed by the one-sided reading from chart `i'`.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

set_option backward.isDefEq.respectTransparency false in
/-- **One-sided source chain rule.** -/
theorem surfaceMapJacobianWithin_chain_source
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {i i' j : ι} {x : M}
    (hx : x ∈ (c i).chart.source) (hx' : x ∈ (c i').chart.source)
    (hj : Φ x ∈ (c j).chart.source) :
    surfaceMapJacobianWithin c Φ i j x =
      surfaceMapJacobianWithin c Φ i' j x *
        euclideanJacobian (fderivWithin ℝ ((c i).coordinateChange (c i')) (range (𝓡∂ 2))
          ((c i).coordinates x)) := by
  let F := (c i').coordinates ∘ (id : M → M) ∘ (c i).coordinates.symm
  let G := (c j).coordinates ∘ Φ ∘ (c i').coordinates.symm
  set z := (c i).coordinates x with hz
  have hzr : z ∈ range (𝓡∂ 2) := mem_range_self _
  have hFz : F z = (c i').coordinates x := by
    simp only [F, z, Function.comp_apply, id]
    rw [(c i).chart.extend_left_inv hx]
  have hF : ContDiffWithinAt ℝ ∞ F (range (𝓡∂ 2)) z :=
    ((contMDiffAt_iff_chartReading (Φ := id) (hc i) (hc i') hx hx').1 (contMDiff_id _)).2
  have hG : ContDiffWithinAt ℝ ∞ G (range (𝓡∂ 2)) (F z) := by
    rw [hFz]
    exact ((contMDiffAt_iff_chartReading (hc i') (hc j) hx' hj).1 (Φ.contMDiff x)).2
  have hFd := (hF.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hGd := (hG.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hst : Tendsto F (𝓝[range (𝓡∂ 2)] z) (𝓝[range (𝓡∂ 2)] F z) :=
    tendsto_nhdsWithin_iff.2 ⟨hF.continuousWithinAt.tendsto,
      Eventually.of_forall fun w => by
        change (𝓡∂ 2) ((c i').chart _) ∈ range (𝓡∂ 2)
        exact mem_range_self _⟩
  have hcomp := hGd.comp_of_tendsto z hFd hst
  have hcont : ContinuousAt (c i).coordinates.symm z :=
    (c i).chart.continuousAt_extend_symm hx
  have hval : (c i).coordinates.symm z = x := by
    simp only [z]
    rw [(c i).chart.extend_left_inv hx]
  have hnhds : (c i').chart.source ∈ 𝓝 ((c i).coordinates.symm z) := by
    rw [hval]; exact (c i').chart.open_source.mem_nhds hx'
  have hev : (c j).coordinates ∘ Φ ∘ (c i).coordinates.symm =ᶠ[𝓝[range (𝓡∂ 2)] z] G ∘ F := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hcont.preimage_mem_nhds hnhds)] with w hw
    change (c j).coordinates (Φ ((c i).coordinates.symm w)) = (c j).coordinates
      (Φ ((c i').coordinates.symm ((c i').coordinates ((c i).coordinates.symm w))))
    rw [(c i').chart.extend_left_inv (I := 𝓡∂ 2)
      (show (c i).coordinates.symm w ∈ _ from hw)]
  have h₁ := hcomp.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin hzr)
  have hFeq : F = (c i).coordinateChange (c i') := rfl
  unfold surfaceMapJacobianWithin
  rw [h₁.fderivWithin ((𝓡∂ 2).uniqueDiffOn z hzr), euclideanJacobian_comp,
    hFd.fderivWithin ((𝓡∂ 2).uniqueDiffOn z hzr), ← hFeq, hFz]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceMapJacobianWithin_chain_source
