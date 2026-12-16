import SurfaceBoundaryFixingOrientation

/-!
# Target-side chain rule for one-sided chart Jacobians

At an arbitrary (possibly boundary) point, the one-sided reading of `Φ` into chart `k`
is the one-sided reading into chart `j` followed by the transition from `j` to `k`.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

set_option backward.isDefEq.respectTransparency false in
/-- **One-sided target chain rule.** -/
theorem surfaceMapJacobianWithin_chain
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {i j k : ι} {x : M}
    (hx : x ∈ (c i).chart.source) (hj : Φ x ∈ (c j).chart.source)
    (hk : Φ x ∈ (c k).chart.source) :
    surfaceMapJacobianWithin c Φ i k x =
      euclideanJacobian (fderivWithin ℝ ((c j).coordinateChange (c k)) (range (𝓡∂ 2))
        ((c j).coordinates (Φ x))) * surfaceMapJacobianWithin c Φ i j x := by
  let F := (c j).coordinates ∘ Φ ∘ (c i).coordinates.symm
  let G := (c k).coordinates ∘ (id : M → M) ∘ (c j).coordinates.symm
  set z := (c i).coordinates x with hz
  have hzr : z ∈ range (𝓡∂ 2) := mem_range_self _
  have hFz : F z = (c j).coordinates (Φ x) := by
    simp only [F, z, Function.comp_apply]
    rw [(c i).chart.extend_left_inv hx]
  have hF : ContDiffWithinAt ℝ ∞ F (range (𝓡∂ 2)) z :=
    ((contMDiffAt_iff_chartReading (hc i) (hc j) hx hj).1 (Φ.contMDiff x)).2
  have hG : ContDiffWithinAt ℝ ∞ G (range (𝓡∂ 2)) (F z) := by
    rw [hFz]
    exact ((contMDiffAt_iff_chartReading (Φ := id) (hc j) (hc k) hj hk).1
      (contMDiff_id _)).2
  have hFd := (hF.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hGd := (hG.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hst : Tendsto F (𝓝[range (𝓡∂ 2)] z) (𝓝[range (𝓡∂ 2)] F z) :=
    tendsto_nhdsWithin_iff.2 ⟨hF.continuousWithinAt.tendsto,
      Eventually.of_forall fun w => by
        change (𝓡∂ 2) ((c j).chart _) ∈ range (𝓡∂ 2)
        exact mem_range_self _⟩
  have hcomp := hGd.comp_of_tendsto z hFd hst
  have hcont : ContinuousAt (Φ ∘ (c i).coordinates.symm) z :=
    Φ.continuous.continuousAt.comp ((c i).chart.continuousAt_extend_symm hx)
  have hval : (Φ ∘ (c i).coordinates.symm) z = Φ x := by
    simp only [z, Function.comp_apply]
    rw [(c i).chart.extend_left_inv hx]
  have hnhds : (c j).chart.source ∈ 𝓝 ((Φ ∘ (c i).coordinates.symm) z) := by
    rw [hval]; exact (c j).chart.open_source.mem_nhds hj
  have hev : (c k).coordinates ∘ Φ ∘ (c i).coordinates.symm =ᶠ[𝓝[range (𝓡∂ 2)] z] G ∘ F := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hcont.preimage_mem_nhds hnhds)] with w hw
    change (c k).coordinates (Φ ((c i).coordinates.symm w)) = (c k).coordinates
      ((c j).coordinates.symm ((c j).coordinates (Φ ((c i).coordinates.symm w))))
    rw [(c j).chart.extend_left_inv (I := 𝓡∂ 2) (show Φ ((c i).coordinates.symm w) ∈ _ from hw)]
  have h₁ := hcomp.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin hzr)
  have hGeq : G = (c j).coordinateChange (c k) := rfl
  unfold surfaceMapJacobianWithin
  rw [h₁.fderivWithin ((𝓡∂ 2).uniqueDiffOn z hzr), euclideanJacobian_comp,
    hFd.fderivWithin ((𝓡∂ 2).uniqueDiffOn z hzr), ← hGeq, ← hFz,
    hGd.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self _))]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceMapJacobianWithin_chain
