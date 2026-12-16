import PlanarAngularForm
import Mathlib.MeasureTheory.Integral.CircleIntegral
noncomputable section
open Complex TauCeti
open scoped Real ContDiff
namespace PLaplaceGenus

/-- The actual cutoff derivative of the pulled-back angular form integrates
to the winding of the normalized positively oriented outer circle. -/
theorem planarAngular_cutoff_integral_eq_index
    (G : ℂ → ℂ) (hG : ContDiff ℝ 2 G) (z₀ : ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hG0 : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, G z ≠ 0)
    (r : ℝ → ℝ) (F : ℝ → Circle) (hr : Differentiable ℝ r)
    (hr0 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, r t ≠ 0)
    (hF : ContDiff ℝ 1 (fun t => (F t : ℂ)))
    (hpolar : ∀ t, G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi)) = (r t : ℂ) * (F t : ℂ))
    {z : Circle} (γ : Path z z) (hγ : ∀ t : ↥unitInterval, γ t = F t) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ z, ‖z - z₀‖ ≤ a → ψ z = 0) ∧ (∀ z, b ≤ ‖z - z₀‖ → ψ z = 1) ∧
      (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        extDeriv (fun z => ψ z • (planarAngularForm (G z)).compContinuousLinearMap (fderiv ℝ G z)) z ![1, I]) =
        (2 * Real.pi) * (circleWinding γ : ℝ) := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := exists_smooth_puncture_cutoff z₀ ha hab
  let α (z : ℂ) := (planarAngularForm (G z)).compContinuousLinearMap (fderiv ℝ G z)
  have hα : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 α z := by
    intro z hz
    exact hG.contDiffAt.differentialForm_pullback ((planarAngularForm_contDiffAt (hG0 z hz)).of_le (by simp))
  have hψi : ∀ θ, ψ (circleMap z₀ a θ) = 0 := by
    intro θ
    apply hψ0
    simp [abs_of_nonneg ha]
  have hψo : ∀ θ, ψ (circleMap z₀ b θ) = 1 := by
    intro θ
    apply hψ1
    have hb : 0 ≤ b := ha.trans hab.le
    simp [abs_of_nonneg hb]
  have hcut := planar_cutoff_annulus_integral z₀ ha hab.le hα (fun z _ => hψ.contDiffAt.of_le (by simp)) hψi hψo
  let c (t : ℝ) := G (circleMap z₀ b t)
  have hc : Differentiable ℝ c := fun t => (hG.differentiable (by norm_num) _).comp t (differentiable_circleMap z₀ b t)
  have hread : (∫ θ in -Real.pi..Real.pi, α (circleMap z₀ b θ) (fun _ => circleMap 0 b θ * I)) =
      ∫ θ in -Real.pi..Real.pi, planarAngularForm (c θ) (fun _ => deriv c θ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hd := ((hG.differentiable (by norm_num) (circleMap z₀ b t)).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_circleMap z₀ b t)
    have hd' : deriv c t = fderiv ℝ G (circleMap z₀ b t) (circleMap 0 b t * I) := hd.deriv
    simp only [α, c, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hd']
  refine ⟨ψ, hψ, hψ0, hψ1, ?_⟩
  change (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, extDeriv (fun z => ψ z • α z) z ![1, I]) = _
  rw [hcut, hread]
  exact circleWinding_eq_local_angular_circulation c hc r F hr hr0 hF hpolar γ hγ

#print axioms planarAngular_cutoff_integral_eq_index
end PLaplaceGenus
