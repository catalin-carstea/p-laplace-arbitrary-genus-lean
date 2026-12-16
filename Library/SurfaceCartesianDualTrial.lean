import BoundaryDilationCurrent
import BoundaryHalfPlaneCompactEnergy

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Matrix Metric
open scoped Manifold ContDiff ENNReal NNReal Topology Gradient InnerProductSpace Distributions

noncomputable section

namespace PLaplaceGenus

private abbrev Plane := ℝ × ℝ
private abbrev H := normalHalfSpace (E := ℝ) 0

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def toNormalPlaneCurrent (J : Plane → Plane) (x : NormalPlane) : NormalPlane :=
  WithLp.toLp 2 (J (WithLp.ofLp x))

def cartesianOutwardComponent (J : Plane → Plane) (y : ℝ) : ℝ := -(J (0, y)).1

theorem memLp_toNormalPlaneCurrent {J : Plane → Plane}
    (hJm : Measurable J) (hJ : ContinuousOn J closedPhysicalHalfPlane) (hJc : HasCompactSupport J) :
    MemLp (toNormalPlaneCurrent J) 2 ((volume : Measure NormalPlane).restrict H) := by
  let e := MeasurableEquiv.toLp 2 (ℝ × ℝ)
  have hI : Integrable (fun q => (J q).1 ^ 2 + (J q).2 ^ 2) halfPlaneMeasure := by
    refine integrable_halfPlane_of_continuousOn_hasCompactSupport
      ((hJ.fst.pow _).add (hJ.snd.pow _)) (HasCompactSupport.intro hJc ?_)
    intro q hq
    have h0 := Function.notMem_support.mp (fun h => hq (subset_tsupport J h))
    simp [h0]
  have hQm : Measurable (fun q => e (J q)) := e.measurable.comp hJm
  have hQ : MemLp (fun q => e (J q)) 2 halfPlaneMeasure := by
    apply (memLp_two_iff_integrable_sq_norm hQm.aestronglyMeasurable).2
    simpa only [e, MeasurableEquiv.toLp_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst,
      WithLp.toLp_snd, Real.norm_eq_abs, sq_abs] using hI
  have hm' : MeasurePreserving (fun x : NormalPlane => WithLp.ofLp x)
      ((volume : Measure NormalPlane).restrict H) halfPlaneMeasure := by
    have hm := measurePreserving_chartProductCoordinates.comp
      chartToNormalPlane.symm.toAffineIsometryEquiv.measurePreserving
    have hset : (chartProductCoordinates ∘ chartToNormalPlane.symm.toAffineIsometryEquiv) ⁻¹' positiveHalfPlane =
        (H : Set NormalPlane) := by
      ext x
      change 0 < x.fst ↔ x ∈ (H : Set NormalPlane)
      exact (mem_normalHalfSpace 0 x).symm
    have hp : MeasurableSet positiveHalfPlane := measurableSet_lt measurable_const measurable_fst
    have hp' : (volume : Measure Plane).restrict positiveHalfPlane = halfPlaneMeasure := by
      rw [halfPlaneMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
      congr 1
      ext q
      simp [positiveHalfPlane]
    have hm := hm.restrict_preimage hp
    rw [hset, hp'] at hm
    exact hm
  exact hQ.comp_measurePreserving hm'

theorem memLp_cartesianOutwardComponent {J : Plane → Plane}
    (hJ : ContinuousOn J closedPhysicalHalfPlane) (hJc : HasCompactSupport J) :
    MemLp (cartesianOutwardComponent J) 2 volume := by
  let A := fun y : ℝ => ((0 : ℝ), y)
  have hA : Continuous A := continuous_const.prodMk continuous_id
  have hmaps : MapsTo A univ closedPhysicalHalfPlane := fun _ _ => (le_rfl : (0 : ℝ) ≤ 0)
  have hC : Continuous (cartesianOutwardComponent J) :=
    continuousOn_univ.mp (hJ.fst.neg.comp hA.continuousOn hmaps)
  have hs : HasCompactSupport (cartesianOutwardComponent J) := by
    refine HasCompactSupport.of_support_subset_isCompact (hJc.isCompact.image continuous_snd) ?_
    intro y hy
    refine ⟨A y, subset_tsupport J ?_, rfl⟩
    intro hz
    exact hy (by simp [cartesianOutwardComponent, A, hz])
  exact hC.memLp_of_hasCompactSupport hs

set_option maxHeartbeats 3000000 in
/-- Cartesian Green identity transported to the canonical normal-plane
Sobolev half-space used by the surface atlas. -/
theorem normalPlane_green_of_cartesian
    (J : Plane → Plane)
    (hGreen : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ q, fderiv ℝ φ q (J q) ∂halfPlaneMeasure) =
        ∫ y, cartesianOutwardComponent J y * φ (0, y))
    (φ : 𝓓((⊤ : Opens NormalPlane), ℝ)) :
    (∫ q, ⟪toNormalPlaneCurrent J q, ∇ (φ : NormalPlane → ℝ) q⟫_ℝ
      ∂(volume : Measure NormalPlane).restrict H) =
      ∫ y, cartesianOutwardComponent J y * φ (WithLp.toLp 2 (0, y)) := by
  let e := MeasurableEquiv.toLp 2 (ℝ × ℝ)
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  let φp : Plane → ℝ := φ ∘ L
  have hφp : ContDiff ℝ 1 φp := (φ.contDiff.of_le (by simp)).comp L.contDiff
  have hφc : HasCompactSupport φp := by
    have hK := L.toHomeomorph.isCompact_preimage.2 φ.hasCompactSupport.isCompact
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro q hq
    exact subset_tsupport _ hq
  have hderiv (q : Plane) : fderiv ℝ φp q = (fderiv ℝ (φ : NormalPlane → ℝ) (L q)).comp L.toContinuousLinearMap :=
    ((φ.contDiff.differentiable (by simp) (L q)).hasFDerivAt.comp q L.toContinuousLinearMap.hasFDerivAt).fderiv
  let F := fun q : NormalPlane => ⟪toNormalPlaneCurrent J q, ∇ (φ : NormalPlane → ℝ) q⟫_ℝ
  have hmp : MeasurePreserving e halfPlaneMeasure ((volume : Measure NormalPlane).restrict H) :=
    volume_preserving_normalHalfSpace
  change (∫ q, F q ∂(volume : Measure NormalPlane).restrict H) = _
  rw [← hmp.integral_comp e.measurableEmbedding F]
  calc
    _ = ∫ q, fderiv ℝ φp q (J q) ∂halfPlaneMeasure := by
      apply integral_congr_ae
      exact Eventually.of_forall fun q => by
        change F (e q) = fderiv ℝ φp q (J q)
        rw [hderiv, ContinuousLinearMap.comp_apply]
        change ⟪L (J q), ∇ (φ : NormalPlane → ℝ) (L q)⟫_ℝ = _
        rw [real_inner_comm, inner_gradient_left]
        rfl
    _ = _ := hGreen φp hφp hφc

end PLaplaceGenus

#print axioms PLaplaceGenus.memLp_toNormalPlaneCurrent
#print axioms PLaplaceGenus.normalPlane_green_of_cartesian
