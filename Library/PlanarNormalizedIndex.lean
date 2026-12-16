import PlanarAngularLocalIndex
noncomputable section
set_option maxHeartbeats 4000000
open Complex TauCeti
open scoped Real ContDiff
namespace PLaplaceGenus

/-- The normalized restriction of a smooth complex map to a zero-free circle
is a smooth based loop, with a smooth positive radius and the exact radial
factorization needed by the local-index Stokes theorem. -/
theorem exists_smooth_normalized_circle
    (G : ℂ → ℂ) (hG : ContDiff ℝ 2 G) (z₀ : ℂ) {b : ℝ} (hb : 0 ≤ b)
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
    apply hG.comp
    apply (contDiff_circleMap z₀ b).comp
    fun_prop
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

/-- The local Stokes index is the winding of the explicitly normalized map
on the outer circle; the cutoff and normalized loop are both constructed. -/
theorem exists_planarAngular_cutoff_integral_eq_normalized_index
    (G : ℂ → ℂ) (hG : ContDiff ℝ 2 G) (z₀ : ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hG0 : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, G z ≠ 0) :
    ∃ (ψ : ℂ → ℝ) (F : ℝ → Circle) (z : Circle) (γ : Path z z),
      ContDiff ℝ ∞ ψ ∧ (∀ z, ‖z - z₀‖ ≤ a → ψ z = 0) ∧
      (∀ z, b ≤ ‖z - z₀‖ → ψ z = 1) ∧
      (∀ t, (F t : ℂ) = G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi)) /
        ‖G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi))‖) ∧
      (∀ t : ↥unitInterval, γ t = F t) ∧
      (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        extDeriv (fun z => ψ z • (planarAngularForm (G z)).compContinuousLinearMap (fderiv ℝ G z)) z ![1, I]) =
        (2 * Real.pi) * (circleWinding γ : ℝ) := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hcircle : ∀ z, ‖z - z₀‖ = b → G z ≠ 0 := by
    intro z hz
    apply hG0 z
    exact ⟨hz ▸ hab.le, hz.le⟩
  obtain ⟨r, F, z, γ, hr, hrpos, hF, hpolar, hFnorm, hγ⟩ :=
    exists_smooth_normalized_circle G hG z₀ hb hcircle
  obtain ⟨ψ, hψ, hψ0, hψ1, hindex⟩ := planarAngular_cutoff_integral_eq_index G hG z₀ ha hab hG0
    r F hr (fun t _ => (hrpos t).ne') hF hpolar γ hγ
  exact ⟨ψ, F, z, γ, hψ, hψ0, hψ1, hFnorm, hγ, hindex⟩

/-- Any smooth cutoff with the same inner and outer values gives the same
normalized local index; this lets a globally chosen surface cutoff be used. -/
theorem planarAngular_givenCutoff_integral_eq_normalized_index
    (G : ℂ → ℂ) (hG : ContDiff ℝ 2 G) (z₀ : ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hG0 : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, G z ≠ 0)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ z, ‖z - z₀‖ ≤ a → ψ z = 0)
    (hψ1 : ∀ z, b ≤ ‖z - z₀‖ → ψ z = 1) :
    ∃ (F : ℝ → Circle) (z : Circle) (γ : Path z z),
      (∀ t, (F t : ℂ) = G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi)) /
        ‖G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi))‖) ∧
      (∀ t : ↥unitInterval, γ t = F t) ∧
      (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        extDeriv (fun z => ψ z • (planarAngularForm (G z)).compContinuousLinearMap (fderiv ℝ G z)) z ![1, I]) =
        (2 * Real.pi) * (circleWinding γ : ℝ) := by
  obtain ⟨ψ', F, z, γ, hψ', hψ0', hψ1', hFnorm, hγ, hindex⟩ :=
    exists_planarAngular_cutoff_integral_eq_normalized_index G hG z₀ ha hab hG0
  let α (z : ℂ) := (planarAngularForm (G z)).compContinuousLinearMap (fderiv ℝ G z)
  have hα : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 α z := by
    intro z hz
    exact hG.contDiffAt.differentialForm_pullback ((planarAngularForm_contDiffAt (hG0 z hz)).of_le (by simp))
  have hinner : ∀ θ, ψ (circleMap z₀ a θ) = 0 := by
    intro θ
    apply hψ0
    simp [abs_of_nonneg ha]
  have houter : ∀ θ, ψ (circleMap z₀ b θ) = 1 := by
    intro θ
    apply hψ1
    have hb : 0 ≤ b := ha.trans hab.le
    simp [abs_of_nonneg hb]
  have hinner' : ∀ θ, ψ' (circleMap z₀ a θ) = 0 := by
    intro θ
    apply hψ0'
    simp [abs_of_nonneg ha]
  have houter' : ∀ θ, ψ' (circleMap z₀ b θ) = 1 := by
    intro θ
    apply hψ1'
    have hb : 0 ≤ b := ha.trans hab.le
    simp [abs_of_nonneg hb]
  have hcut := planar_cutoff_annulus_integral z₀ ha hab.le hα (fun z _ => hψ.contDiffAt) hinner houter
  have hcut' := planar_cutoff_annulus_integral z₀ ha hab.le hα
    (fun z _ => hψ'.contDiffAt.of_le (by simp)) hinner' houter'
  refine ⟨F, z, γ, hFnorm, hγ, ?_⟩
  change (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, extDeriv (fun z => ψ z • α z) z ![1, I]) = _
  change (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, extDeriv (fun z => ψ' z • α z) z ![1, I]) = _ at hindex
  rw [hcut, ← hcut']
  exact hindex

#print axioms exists_smooth_normalized_circle
#print axioms exists_planarAngular_cutoff_integral_eq_normalized_index
#print axioms planarAngular_givenCutoff_integral_eq_normalized_index
end PLaplaceGenus
