import SurfaceAngularSmooth
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open Bundle TauCeti
open scoped Manifold ContDiff
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- Evaluating the pulled-back angular form on a curve velocity gives the
angular form evaluated on the actual derivative of the complex curve. -/
theorem surfaceAngularForm_curve_readout {f : M → ℂ} {c : ℝ → M} {t : ℝ}
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f (c t))
    (hc : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) c t) :
    surfaceAngularForm f (c t)
      (fun _ => mfderiv 𝓘(ℝ) (𝓡∂ 2) c t ((NormedSpace.fromTangentSpace t).symm 1)) =
    planarAngularForm (f (c t)) (fun _ => deriv (f ∘ c) t) := by
  have hcomp := mfderiv_comp t hf hc
  have heval := congrArg (fun L => (NormedSpace.fromTangentSpace (f (c t)))
    (L ((NormedSpace.fromTangentSpace t).symm 1))) hcomp
  rw [mfderiv_eq_fderiv] at heval
  change (fderiv ℝ (f ∘ c) t) 1 = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (c t)
    (mfderiv 𝓘(ℝ) (𝓡∂ 2) c t ((NormedSpace.fromTangentSpace t).symm 1)) at heval
  rw [fderiv_apply_one_eq_deriv] at heval
  change planarAngularForm (f (c t))
    (fun _ => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (c t)
      (mfderiv 𝓘(ℝ) (𝓡∂ 2) c t ((NormedSpace.fromTangentSpace t).symm 1))) = _
  congr 2
  funext j
  exact heval.symm

#print axioms surfaceAngularForm_curve_readout
end PLaplaceGenus
