import NaturalTraceGraphSmooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- The normal and parameter directional derivatives satisfy the bounds
needed to transfer signed distortion through the nonconstant shear. -/
theorem naturalTraceGraph_fderiv_bounds {s b n M : ℝ} (hs : 0 ≤ s) (hM : |b| < M) :
    let G := fun q : ℝ × ℝ => naturalTraceGraph hs q.1 q.2
    let P := fderiv ℝ G (b, n)
    |P (0, 1)| ≤ s / 2 ∧
    |P (1, 0)| ≤ ((1 + s / 2) * (1 + s) * (2 + 2 * M) ^ s) * (1 + |n|) := by
  intro G P
  have hM₀ : 0 ≤ M := (abs_nonneg b).trans hM.le
  by_cases hD : DifferentiableAt ℝ G (b, n)
  · let A := ((1 + s / 2) * (1 + s) * (2 + 2 * M) ^ s) * (1 + |n|)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hN : HasDerivAt (naturalTraceGraph hs b) (P (0, 1)) n := by
      have hcurve : HasDerivAt (fun u : ℝ => (b, u)) (0, 1) n :=
        (hasDerivAt_const n b).prodMk (hasDerivAt_id n)
      exact hD.hasFDerivAt.comp_hasDerivAt n hcurve
    have hB : HasDerivAt (fun u => naturalTraceGraph hs u n) (P (1, 0)) b := by
      have hcurve : HasDerivAt (fun u : ℝ => (u, n)) (1, 0) b :=
        (hasDerivAt_id b).prodMk (hasDerivAt_const b n)
      exact hD.hasFDerivAt.comp_hasDerivAt b hcurve
    constructor
    · have h := norm_deriv_le_of_lipschitz (x₀ := n) (lipschitz_naturalTraceGraph hs b)
      rwa [hN.deriv, Real.norm_eq_abs] at h
    · have hnear : ∀ᶠ t : ℝ in 𝓝 b, |t| < M :=
        continuous_abs.continuousAt.eventually (Iio_mem_nhds hM)
      have hbound : ‖deriv (fun u => naturalTraceGraph hs u n) b‖ ≤ A :=
        norm_deriv_le_of_lip' hA (by
          filter_upwards [hnear] with t ht
          simpa only [Real.norm_eq_abs] using
            naturalTraceGraph_parameter_linear_growth hs hM₀ ht.le hM.le n)
      simpa only [hB.deriv, Real.norm_eq_abs] using hbound
  · simp only [P, fderiv_zero_of_not_differentiableAt hD, zero_apply, abs_zero]
    constructor <;> positivity

end PLaplaceGenus

#print axioms PLaplaceGenus.naturalTraceGraph_fderiv_bounds
