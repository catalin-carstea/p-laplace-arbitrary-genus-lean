import WolffMollifiedFluxError
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

noncomputable section

open ContinuousLinearMap MeasureTheory MeasureTheory.Measure TopologicalSpace Filter TauCeti
open scoped ContDiff Convolution ENNReal Topology

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ]

/-- The normalized shrinking bumps used in Sobolev approximation also
have the exact dilation needed for the commutator estimates. -/
theorem normed_shrinking_eq_scaledMollifier {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (ContDiffBump.shrinking hR n : ContDiffBump (0 : E)).normed μ =
      scaledMollifier ((n : ℝ) + 1)
        ((ContDiffBump.shrinking hR 0 : ContDiffBump (0 : E)).normed μ) := by
  let r : ℝ := (n : ℝ) + 1
  have hr : 0 < r := by dsimp [r]; positivity
  let phi : ContDiffBump (0 : E) := ContDiffBump.shrinking hR 0
  let psi : ContDiffBump (0 : E) := ContDiffBump.shrinking hR n
  have hp (x : E) : psi x = phi (r • x) := ContDiffBump.shrinking_apply_eq hR n x
  have hi : (∫ x, psi x ∂μ) = (r ^ Module.finrank ℝ E)⁻¹ * ∫ x, phi x ∂μ := by
    simp_rw [hp]
    rw [integral_comp_smul_of_nonneg μ (phi : E → ℝ) r (hR := hr.le)]
    rfl
  funext x
  change psi.normed μ x = scaledMollifier r (phi.normed μ) x
  rw [ContDiffBump.normed_def, hp, hi, scaledMollifier, ContDiffBump.normed_def]
  rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm, mul_div_assoc]

/-- Scalar mollification by a normalized bump has the usual L²
representative, with a contraction and strong convergence. -/
theorem normedBumpLp_ae_eq_scalarMollification (φ : ContDiffBump (0 : E)) (u : Lp ℝ 2 μ) :
    (normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) φ μ u : E → ℝ)
      =ᵐ[μ] scalarMollification μ (φ.normed μ) u := by
  have hflip : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm _ _
  have hConv := normedBumpLp_ae_eq_convolution (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) φ (Lp.memLp u)
  rw [Lp.toLp_coeFn] at hConv
  exact hConv.trans (Filter.Eventually.of_forall fun x => by
    change (φ.normed μ ⋆[lsmul ℝ ℝ, μ] (u : E → ℝ)) x =
      ((u : E → ℝ) ⋆[lsmul ℝ ℝ, μ] φ.normed μ) x
    rw [← convolution_flip, hflip])

#print axioms normed_shrinking_eq_scaledMollifier
#print axioms normedBumpLp_ae_eq_scalarMollification

end PLaplaceGenus.Wolff
