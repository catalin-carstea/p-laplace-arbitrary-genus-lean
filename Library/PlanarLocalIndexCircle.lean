import PlanarLocalIndexLocal
noncomputable section
set_option maxHeartbeats 4000000
open Complex TauCeti MeasureTheory Set
open scoped Real ContDiff
namespace PLaplaceGenus
theorem planarAngular_circleCutoff_integral_eq_normalized_index
    (G : ℂ → ℂ) (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hG : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 2 G z)
    (hG0 : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, G z ≠ 0)
    (ψ : ℂ → ℝ)
    (hψ : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 ψ z)
    (hψ0 : ∀ θ, ψ (circleMap z₀ a θ) = 0)
    (hψ1 : ∀ θ, ψ (circleMap z₀ b θ) = 1) :
    ∃ (F : ℝ → Circle) (z : Circle) (γ : Path z z),
      (∀ t, (F t : ℂ) = G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi)) /
        ‖G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi))‖) ∧
      (∀ t : ↥unitInterval, γ t = F t) ∧
      (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        extDeriv (fun z => ψ z • (planarAngularForm (G z)).compContinuousLinearMap (fderiv ℝ G z)) z ![1, I]) =
        (2 * Real.pi) * (circleWinding γ : ℝ) := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hcircle (t : ℝ) : circleMap z₀ b t ∈
      {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
    simp only [mem_ofPred_eq, circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hb]
    exact ⟨hab.le, le_rfl⟩
  have hcircle' : ∀ z, ‖z - z₀‖ = b → z ∈
      {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
    intro z hz
    exact ⟨hz ▸ hab.le, hz.le⟩
  obtain ⟨r, F, z, γ, hr, hrpos, hF, hpolar, hFnorm, hγ⟩ :=
    exists_smooth_normalized_circle_of_circle_smooth G z₀ hb
      (fun z hz => hG z (hcircle' z hz)) (fun z hz => hG0 z (hcircle' z hz))
  let α (z : ℂ) := (planarAngularForm (G z)).compContinuousLinearMap (fderiv ℝ G z)
  have hα : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 α z := by
    intro z hz
    exact (hG z hz).differentialForm_pullback ((planarAngularForm_contDiffAt (hG0 z hz)).of_le (by simp))
  have hinner := hψ0
  have houter := hψ1
  have hcut := planar_cutoff_annulus_integral z₀ ha hab.le hα hψ hinner houter
  let c (t : ℝ) := G (circleMap z₀ b t)
  have hc : Differentiable ℝ c := fun t =>
    ((hG _ (hcircle t)).differentiableAt (by norm_num)).comp t (differentiable_circleMap z₀ b t)
  have hread : (∫ θ in -Real.pi..Real.pi, α (circleMap z₀ b θ) (fun _ => circleMap 0 b θ * I)) =
      ∫ θ in -Real.pi..Real.pi, planarAngularForm (c θ) (fun _ => deriv c θ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hd := ((hG _ (hcircle t)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_circleMap z₀ b t)
    have hd' : deriv c t = fderiv ℝ G (circleMap z₀ b t) (circleMap 0 b t * I) := hd.deriv
    simp only [α, c, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hd']
  refine ⟨F, z, γ, hFnorm, hγ, ?_⟩
  change (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, extDeriv (fun z => ψ z • α z) z ![1, I]) = _
  rw [hcut, hread]
  exact circleWinding_eq_local_angular_circulation c hc r F hr (fun t _ => (hrpos t).ne') hF hpolar γ hγ

#print axioms planarAngular_circleCutoff_integral_eq_normalized_index
end PLaplaceGenus
