import IntrinsicSurfaceMetric

open Set Bundle Matrix
open scoped Manifold ContDiff

namespace PLaplaceGenus
noncomputable section

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Multiply the fiberwise metric pairing by a positive continuous scalar function. -/
def IntrinsicMetric.rescale (g : IntrinsicMetric M) (a : M → ℝ) (ha : Continuous a)
    (haPos : ∀ x, 0 < a x) : IntrinsicMetric M where
  inner x := a x • g.inner x
  symm x v w := by simp only [_root_.smul_apply, g.symm x v w]
  pos x v hv := by
    simpa only [_root_.smul_apply, smul_eq_mul]
      using mul_pos (haPos x) (g.pos x v hv)
  isVonNBounded x := by
    let s := Real.sqrt (a x)
    have hs : s ≠ 0 := (Real.sqrt_pos.2 (haPos x)).ne'
    let T := TangentSpace (𝓡∂ 2) x
    let L : T →L[ℝ] T := s⁻¹ • ContinuousLinearMap.id ℝ T
    refine ((g.isVonNBounded x).image L).subset ?_
    intro v hv
    refine ⟨s • v, ?_, ?_⟩
    · change g.inner x (s • v) (s • v) < 1
      change (a x • g.inner x) v v < 1 at hv
      simpa only [_root_.smul_apply, smul_eq_mul, map_smul,
        mul_assoc, ← mul_assoc s s, show s * s = a x from Real.mul_self_sqrt (haPos x).le]
        using hv
    · change s⁻¹ • (s • v) = v
      simp [smul_smul, hs]
  continuous := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [FiberBundle.continuousAt_section]
    have h := (FiberBundle.continuousAt_section
      (SurfacePlane →L[ℝ] SurfacePlane →L[ℝ] ℝ) (s := g.inner) x).mp g.continuous.continuousAt
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] at h ⊢
    exact ha.continuousAt.smul h

@[simp]
theorem IntrinsicMetric.rescale_inner (g : IntrinsicMetric M) (a : M → ℝ)
    (ha : Continuous a) (haPos : ∀ x, 0 < a x) (x : M)
    (v w : TangentSpace (𝓡∂ 2) x) :
    (g.rescale a ha haPos).inner x v w = a x * g.inner x v w := rfl

theorem intrinsicChartPlaneMetric_rescale (g : IntrinsicMetric M) (a : M → ℝ)
    (ha : Continuous a) (haPos : ∀ x, 0 < a x) (c : RelativelyCompactSurfaceChart M)
    (q : SurfacePlane) :
    intrinsicChartPlaneMetric (g.rescale a ha haPos) c q =
      a (c.coordinates.symm q) • intrinsicChartPlaneMetric g c q := rfl

#print axioms IntrinsicMetric.rescale
#print axioms intrinsicChartPlaneMetric_rescale

end
end PLaplaceGenus
