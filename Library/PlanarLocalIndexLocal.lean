import PlanarNormalizedIndex
noncomputable section
set_option maxHeartbeats 4000000
open Complex TauCeti Set
open scoped Real ContDiff
namespace PLaplaceGenus
theorem exists_smooth_normalized_circle_of_circle_smooth
    (G : ℂ → ℂ) (z₀ : ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hG : ∀ z, ‖z - z₀‖ = b → ContDiffAt ℝ 2 G z)
    (hG0 : ∀ z, ‖z - z₀‖ = b → G z ≠ 0) :
    ∃ (r : ℝ → ℝ) (F : ℝ → Circle) (z : Circle) (γ : Path z z),
      Differentiable ℝ r ∧ (∀ t, 0 < r t) ∧
      ContDiff ℝ 1 (fun t => (F t : ℂ)) ∧
      (∀ t, G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi)) = (r t : ℂ) * (F t : ℂ)) ∧
      (∀ t, (F t : ℂ) = G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi)) /
        ‖G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi))‖) ∧
      (∀ t : ↥unitInterval, γ t = F t) := by
  let c (t : ℝ) := G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi))
  have hc : ContDiff ℝ 2 c := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have hm : ‖circleMap z₀ b ((2 * Real.pi) * t - Real.pi) - z₀‖ = b := by
      simp [abs_of_nonneg hb]
    have hcirc : ContDiff ℝ 2 (fun t : ℝ => circleMap z₀ b ((2 * Real.pi) * t - Real.pi)) := by
      apply (contDiff_circleMap z₀ b).comp
      fun_prop
    exact (hG _ hm).comp t hcirc.contDiffAt
  have hc0 (t : ℝ) : c t ≠ 0 := by
    apply hG0
    simp [abs_of_nonneg hb]
  let r (t : ℝ) := ‖c t‖
  have hrpos (t : ℝ) : 0 < r t := norm_pos_iff.mpr (hc0 t)
  have hrC : ContDiff ℝ 1 r := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((hc.contDiffAt.norm ℝ (hc0 t)).of_le (by norm_num))
  have hratio : ContDiff ℝ 1 (fun t => c t / (r t : ℂ)) := by
    have hnum : ContDiff ℝ 1 c := hc.of_le (by norm_num)
    have hden : ContDiff ℝ 1 (fun t => (r t : ℂ)) := Complex.ofRealCLM.contDiff.comp hrC
    have hi := hden.inv (fun t => Complex.ofReal_ne_zero.mpr (ne_of_gt (hrpos t)))
    simp_rw [div_eq_mul_inv]
    exact hnum.mul hi
  let F (t : ℝ) : Circle := ⟨c t / (r t : ℂ), by
    change c t / (r t : ℂ) ∈ Metric.sphere 0 1
    rw [Metric.mem_sphere, dist_zero_right]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrpos t)]
    exact div_self (ne_of_gt (hrpos t))⟩
  have hFc : Continuous F := hratio.continuous.subtype_mk _
  have hperiod : c 1 = c 0 := by
    have h := periodic_circleMap z₀ b (-Real.pi)
    have he : -Real.pi + 2 * Real.pi = 2 * Real.pi * 1 - Real.pi := by ring
    simpa only [c, mul_zero, zero_sub, he] using congrArg G h
  have hFend : F 1 = F 0 := by
    apply Subtype.ext
    change c 1 / (r 1 : ℂ) = c 0 / (r 0 : ℂ)
    rw [show r 1 = r 0 from congrArg norm hperiod, hperiod]
  let γ : Path (F 0) (F 0) := ⟨⟨fun t => F t, hFc.comp continuous_subtype_val⟩, rfl, hFend⟩
  refine ⟨r, F, F 0, γ, hrC.differentiable (by norm_num), hrpos, hratio, ?_, fun _ => rfl, fun _ => rfl⟩
  intro t
  change c t = (r t : ℂ) * (c t / (r t : ℂ))
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt (hrpos t))]


/-- Local chart version: only germs of G and the cutoff on the annulus are
needed; no global extension of the chart reading is assumed. -/
theorem planarAngular_localCutoff_integral_eq_normalized_index
    (G : ℂ → ℂ) (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hG : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 2 G z)
    (hG0 : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, G z ≠ 0)
    (ψ : ℂ → ℝ)
    (hψ : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 ψ z)
    (hψ0 : ∀ z, ‖z - z₀‖ ≤ a → ψ z = 0)
    (hψ1 : ∀ z, b ≤ ‖z - z₀‖ → ψ z = 1) :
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
  have hinner : ∀ θ, ψ (circleMap z₀ a θ) = 0 := by
    intro θ
    apply hψ0
    simp [abs_of_nonneg ha]
  have houter : ∀ θ, ψ (circleMap z₀ b θ) = 1 := by
    intro θ
    apply hψ1
    simp [abs_of_nonneg hb]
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

#print axioms exists_smooth_normalized_circle_of_circle_smooth
#print axioms planarAngular_localCutoff_integral_eq_normalized_index
end PLaplaceGenus
