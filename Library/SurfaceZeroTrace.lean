import SurfaceInteriorTestLift
import SurfaceInteriorAmbientExtension
import SurfaceSectionLocality
import SurfaceSectionPartition
import SurfaceInnerAmbientCutoff
import SurfaceLocalizedZeroTrace
import SurfaceWeightedLocalization

open Function MeasureTheory Set Metric TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Gradient Distributions BigOperators

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

private abbrev H := normalHalfSpace (E := ℝ) 0

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- On a compact bordered surface covered by the inner chart windows, the kernel
of the boundary trace is the Sobolev closure of the smooth interior test sections. -/
theorem ker_surfaceBoundaryTraceL_eq_closure_smoothInteriorSection
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) :
    ((surfaceBoundaryTraceL c hc horient hp hpTop).ker : Set _) =
      closure {u | IsSmoothInteriorSection c hc horient hpTop u} := by
  classical
  refine Subset.antisymm ?_ (closure_isSmoothInteriorSection_subset_ker_surfaceBoundaryTraceL
    c hc horient hpTop hp)
  intro u hu
  change surfaceBoundaryTraceL c hc horient hp hpTop u = 0 at hu
  obtain ⟨ρ, hρ⟩ := exists_surfaceChart_inner_partition c hcover
  have hρout : ρ.IsSubordinate (fun j => (c j).source) :=
    fun j => (hρ j).trans (c j).innerSource_subset_source
  obtain ⟨G, hG, hsum⟩ := exists_supportedAtlasSection_partition c hc horient hpTop ρ hρout
  let C := smoothInteriorClosure c hc horient hpTop
  change u ∈ C
  rw [← hsum u]
  apply C.sum_mem
  intro j _
  let d := c j
  obtain ⟨χ, hχ, _, hχs, hχone⟩ :=
    d.exists_innerAmbientCutoff (ρ j) (isClosed_tsupport _).isCompact (hρ j)
  let i := chartToNormalPlane
  let ψ : NormalPlane → ℝ := χ ∘ i.symm
  have hψ : ContDiff ℝ ∞ ψ := hχ.comp i.symm.toContinuousLinearEquiv.contDiff
  have hψs : tsupport ψ ⊆ ball (i d.center.val) (d.radius / 2) := by
    intro w hw
    have h := hχs (tsupport_comp_subset_preimage χ i.symm.continuous hw)
    rw [mem_ball, ← i.apply_symm_apply w, i.dist_map]
    exact h
  have hψc : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (hψs.trans ball_subset_closedBall)
  obtain ⟨B, hB, hψB, hgradB⟩ :=
    (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  have htrace : ∀ᵐ y ∂(volume.restrict d.innerBoundaryWindow),
      (d.chartFractionalTraceL hp hpTop (u.1 j)).1.1 y = 0 := by
    have h := coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop u j
    rw [hu, map_zero] at h
    exact h.symm.trans (Lp.coeFn_zero ℝ p _)
  let v : W1p volume H p :=
    W1p.contDiffSMulL ψ hψ hB (fun w _ => hψB w) (fun w _ => hgradB w)
      (d.normalLocalizationInnerL p (u.1 j))
  have hv : v ∈ w1p0Submodule volume H p :=
    d.contDiffSMul_normalLocalizationInnerL_mem_w1p0Submodule
      hp hpTop (u.1 j) htrace hψ hψs hB hψB hgradB
  have hψone (x : M) (hx : x ∈ tsupport (ρ j)) :
      ψ (chartToNormalPlane (d.coordinates x)) = 1 := by
    change χ (i.symm (i (d.coordinates x))) = 1
    rw [i.symm_apply_apply]
    exact hχone x hx
  have hw := d.weightedValue_fromNormalHalfSpaceL_contDiffSMulL_ae
    (hc j) (u.1 j) (hρ j) hψ hψone hB hψB hgradB
  have hrec : G j (d.fromNormalHalfSpaceL p v) = G j (u.1 j) :=
    supportedAtlasSection_eq_of_weightedValue_ae c hc horient hpTop j (hρout j) (G j) (hG j) hw
  rw [← hrec]
  let L := (G j).comp (d.fromNormalHalfSpaceL p)
  change L v ∈ C
  refine w1p0Submodule_subset_of_isClosed (s := L ⁻¹' (C : Set _))
    (isClosed_closure.preimage L.continuous) (fun φ => ?_) hv
  apply subset_closure
  change IsSmoothInteriorSection c hc horient hpTop
    (G j (d.fromNormalHalfSpaceL p (W1p.ofTestFunctionₗ volume H p φ)))
  have hχout : tsupport χ ⊆ ball d.center.val d.radius :=
    hχs.trans (ball_subset_ball (by linarith [d.radius_pos]))
  obtain ⟨hη, hηs, hηpos⟩ := d.chartCutoff_mul_normalTest hχ hχout φ
  let η : ChartPlane → ℝ := fun q => χ q * φ (i q)
  let β := d.source.indicator (η ∘ d.coordinates)
  obtain ⟨hβ, hβc, hβI⟩ := d.smooth_interior_ambientExtension (hc j) hη hηs hηpos
  let f : M → ℝ := ρ j * β
  refine isSmoothInteriorSection_supported_halfSpaceTest c hc horient hpTop j (hρout j)
    (G j) (hG j) φ (f := f) ((ρ j).contMDiff.mul hβ) hβc.mul_left
    (tsupport_mul_subset_right.trans hβI) ?_
  intro x
  change ρ j x * β x = ρ j x * φ (i (d.coordinates x))
  by_cases hx : ρ j x = 0
  · rw [hx, zero_mul, zero_mul]
  · have hxs := subset_tsupport _ hx
    rw [show β x = η (d.coordinates x) from indicator_of_mem (hρout j hxs) _]
    change ρ j x * (χ (d.coordinates x) * φ (i (d.coordinates x))) = _
    rw [hχone x hxs, one_mul]

#print axioms ker_surfaceBoundaryTraceL_eq_closure_smoothInteriorSection

end PLaplaceGenus.RelativelyCompactSurfaceChart
