import SurfaceDevelopingTestHilbert
import Proof.HilbertAdjointRightInverse

noncomputable section

set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter MeasureTheory
open scoped ContDiff Manifold ENNReal InnerProductSpace

namespace PLaplaceGenus

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] {O : Set M}

local notation "V" => (SurfaceCompactSmoothTests O)

theorem surfaceCompactSmoothTestsToLp_norm_restrict (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (f : V) :
    ‖surfaceCompactSmoothTestsToLp (μ.restrict O) f‖ =
      ‖surfaceCompactSmoothTestsToLp μ f‖ := by
  change ‖(surfaceCompactSmoothTests_memLp (μ.restrict O) f).toLp f.val‖ =
    ‖(surfaceCompactSmoothTests_memLp μ f).toLp f.val‖
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_restrict_eq_of_support_subset
    (surfaceCompactSmoothTests_memLp μ f).aestronglyMeasurable
    ((subset_tsupport _).trans f.property.2.2)]

/-- A lower bound for the adjoint on compactly supported smooth tests
gives the bounded distributional solution operator on the testing region.
Functions on that region are represented by L² for the restricted measure. -/
theorem surfaceTests_distributionalL2RightInverse (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (Pstar : Module.End ℝ V) (C : ℝ) (hC : 0 ≤ C)
    (hEstimate : ∀ f : V, ‖surfaceCompactSmoothTestsToLp μ f‖ ≤
      C * ‖surfaceCompactSmoothTestsToLp μ (Pstar f)‖) :
    let ν := μ.restrict O
    let J := surfaceCompactSmoothTestsToLp (O := O) ν
    ∃ R : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν, ‖R‖ ≤ C ∧
      (∀ (F : Lp ℝ 2 ν) (f : V),
        (∫ x, (R F : M → ℝ) x * (Pstar f).val x ∂ν) = ∫ x, (F : M → ℝ) x * f.val x ∂ν) ∧
      (∀ F, R F ∈ (J.comp Pstar).range.topologicalClosure) := by
  intro ν J
  let A := J.comp Pstar
  have hLocal (f : V) : ‖J f‖ ≤ C * ‖A f‖ := by
    change ‖surfaceCompactSmoothTestsToLp (μ.restrict O) f‖ ≤
      C * ‖surfaceCompactSmoothTestsToLp (μ.restrict O) (Pstar f)‖
    rw [surfaceCompactSmoothTestsToLp_norm_restrict, surfaceCompactSmoothTestsToLp_norm_restrict]
    exact hEstimate f
  obtain ⟨R, hR, hIdentity, hrange⟩ := hilbert_adjoint_right_inverse J A C hC hLocal
  refine ⟨R, hR, ?_, hrange⟩
  intro F f
  have h := hIdentity F f
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at h
  calc
    _ = ∫ x, ⟪(R F : M → ℝ) x, (A f : M → ℝ) x⟫_ℝ ∂ν := by
      apply integral_congr_ae
      filter_upwards [surfaceCompactSmoothTestsToLp_ae ν (Pstar f)] with x hx
      change (R F : M → ℝ) x * (Pstar f).val x =
        ⟪(R F : M → ℝ) x, (surfaceCompactSmoothTestsToLp ν (Pstar f) : M → ℝ) x⟫_ℝ
      rw [hx]
      simp [mul_comm]
    _ = ∫ x, ⟪(F : M → ℝ) x, (J f : M → ℝ) x⟫_ℝ ∂ν := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [surfaceCompactSmoothTestsToLp_ae ν f] with x hx
      change ⟪(F : M → ℝ) x, (surfaceCompactSmoothTestsToLp ν f : M → ℝ) x⟫_ℝ =
        (F : M → ℝ) x * f.val x
      rw [hx]
      simp [mul_comm]

/-- The scaled right inverse of the differential operator, using the
adjoint estimate with linear dependence on the wavelength. -/
theorem surfaceTests_scaledDistributionalL2RightInverse
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (Pstar : Module.End ℝ V) (h C : ℝ) (hh : 0 < h) (hC : 0 ≤ C)
    (hEstimate : ∀ f : V, ‖surfaceCompactSmoothTestsToLp μ f‖ ≤
      (C * h) * ‖surfaceCompactSmoothTestsToLp μ (Pstar f)‖) :
    let ν := μ.restrict O
    let J := surfaceCompactSmoothTestsToLp (O := O) ν
    ∃ R : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν, ‖R‖ ≤ C / h ∧
      (∀ (F : Lp ℝ 2 ν) (f : V),
        (∫ x, (R F : M → ℝ) x * ((h ^ 2) • Pstar f).val x ∂ν) =
          ∫ x, (F : M → ℝ) x * f.val x ∂ν) ∧
      (∀ F, R F ∈ (J.comp ((h ^ 2) • Pstar)).range.topologicalClosure) := by
  apply surfaceTests_distributionalL2RightInverse μ ((h ^ 2) • Pstar) (C / h) (div_nonneg hC hh.le)
  intro f
  rw [LinearMap.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  calc
    _ ≤ (C * h) * ‖surfaceCompactSmoothTestsToLp μ (Pstar f)‖ := hEstimate f
    _ = _ := by field_simp

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceCompactSmoothTestsToLp_norm_restrict
#print axioms PLaplaceGenus.surfaceTests_distributionalL2RightInverse
#print axioms PLaplaceGenus.surfaceTests_scaledDistributionalL2RightInverse
