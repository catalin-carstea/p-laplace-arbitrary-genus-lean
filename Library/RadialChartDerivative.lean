import RadialBeltramiComposition
import ConjugateChartWirtinger

open Function Complex TauCeti
open scoped ComplexConjugate InnerProductSpace ContDiff

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E

theorem radialGradientPower_ne_zero_of_ne_zero {s : ℝ} {a : E} (ha : a ≠ 0) :
    radialGradientPower s a ≠ 0 := by
  rw [radialGradientPower]
  exact smul_ne_zero (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _).ne' ha

theorem radialGradientPower_inverse_right {s : ℝ} (hs : -1 < s) (a : E) :
    radialGradientPower s (radialGradientPower ((s + 1)⁻¹ - 1) a) = a := by
  have hs₁ : 0 < s + 1 := by linarith
  have hb : -1 < (s + 1)⁻¹ - 1 := by linarith [inv_pos.mpr hs₁]
  have h := radialGradientPower_inverse hb a
  rwa [show (((s + 1)⁻¹ - 1 + 1)⁻¹ - 1) = s by simp only [sub_add_cancel, inv_inv, add_sub_cancel_right]] at h

/-- Differentiated inverse identity at a noncritical value. -/
theorem fderiv_radialGradientPower_comp_inverse {s : ℝ} (hs : -1 < s)
    {a : E} (ha : a ≠ 0) (D : M) :
    let N := radialGradientPower s a
    let b := (s + 1)⁻¹ - 1
    (fderiv ℝ (radialGradientPower s) a).comp
      ((fderiv ℝ (radialGradientPower b) N).comp D) = D := by
  intro N b
  have hN : N ≠ 0 := radialGradientPower_ne_zero_of_ne_zero ha
  have h : DifferentiableAt ℝ (radialGradientPower s) a :=
    (hasFDerivAt_radialGradientPower_ne_zero (a := s) ha).differentiableAt
  have h' : DifferentiableAt ℝ (radialGradientPower b) N :=
    (hasFDerivAt_radialGradientPower_ne_zero (a := b) hN).differentiableAt
  have hAt : HasFDerivAt (radialGradientPower s) (fderiv ℝ (radialGradientPower s) a)
      (radialGradientPower b N) := by
    rw [show radialGradientPower b N = a from radialGradientPower_inverse hs a]
    exact h.hasFDerivAt
  have hcomp := hAt.comp N h'.hasFDerivAt
  rw [show radialGradientPower s ∘ radialGradientPower b = id from
    funext (radialGradientPower_inverse_right hs)] at hcomp
  have hId := (hasFDerivAt_id (𝕜 := ℝ) N).unique hcomp
  rw [← ContinuousLinearMap.comp_assoc, ← hId, ContinuousLinearMap.id_comp]

/-- A conjugated chart derivative commutes with the radial change
of dependent variable, keeping the source complex orientation. -/
theorem conjugateChartDerivative_radial_comp (s : ℝ) {a : E} (ha : a ≠ 0) (T : M) :
    conjugateChartDerivative ((fderiv ℝ (radialGradientPower s) a).comp T) =
    (fderiv ℝ (radialGradientPower s) (conjugateChartIso a)).comp (conjugateChartDerivative T) := by
  have hcomplex : conjugateChartIso a ≠ 0 := fun h =>
    ha (conjugateChartIso.injective (h.trans conjugateChartIso.map_zero.symm))
  have hA : HasFDerivAt (radialGradientPower s : E → E)
      (fderiv ℝ (radialGradientPower s) a) a :=
    (hasFDerivAt_radialGradientPower_ne_zero (a := s) ha).differentiableAt.hasFDerivAt
  have hC : HasFDerivAt (radialGradientPower s : ℂ → ℂ)
      (fderiv ℝ (radialGradientPower s) (conjugateChartIso a)) (conjugateChartIso a) :=
    (hasFDerivAt_radialGradientPower_ne_zero (a := s) hcomplex).differentiableAt.hasFDerivAt
  let G : E →L[ℝ] ℂ := conjugateChartIso.toContinuousLinearMap
  have h₁ := G.hasFDerivAt.comp a hA
  have h₂ := hC.comp a G.hasFDerivAt
  have h₁' : HasFDerivAt (radialGradientPower s ∘ conjugateChartIso)
      (G.comp (fderiv ℝ (radialGradientPower s) a)) a := by
    change HasFDerivAt (conjugateChartIso ∘ radialGradientPower s) _ a at h₁
    rwa [show conjugateChartIso ∘ radialGradientPower s =
      radialGradientPower s ∘ conjugateChartIso from funext (conjugateChartIso_radialGradientPower s)] at h₁
  have heq := h₁'.unique h₂
  unfold conjugateChartDerivative
  rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, heq,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

theorem chartDerivativeZ_radial_comp (s : ℝ) {a : E} (ha : a ≠ 0) (T : M) :
    let z := conjugateChartIso a
    chartDerivativeZ ((fderiv ℝ (radialGradientPower s) a).comp T) =
      chartDerivativeZ T * radialWirtingerZ s z + conj (chartDerivativeBarZ T) * radialWirtingerBarZ s z := by
  intro z
  have hz : z ≠ 0 := fun h => ha (conjugateChartIso.injective (h.trans conjugateChartIso.map_zero.symm))
  have h := conjugateChartDerivative_radial_comp s ha T
  rw [conjugateChartDerivative_eq, conjugateChartDerivative_eq T,
    fderiv_radialGradientPower_eq_wirtingerPartsCLM s hz, wirtingerPartsCLM_comp] at h
  have h₁ := congrArg (fun D : ℂ →L[ℝ] ℂ => (D 1 - Complex.I * D Complex.I)/2) h
  simp only [wirtingerPartsCLM_apply, map_one, Complex.conj_I, smul_eq_mul] at h₁
  convert h₁ using 1 <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem chartDerivativeBarZ_radial_comp (s : ℝ) {a : E} (ha : a ≠ 0) (T : M) :
    let z := conjugateChartIso a
    chartDerivativeBarZ ((fderiv ℝ (radialGradientPower s) a).comp T) =
      chartDerivativeBarZ T * radialWirtingerZ s z + conj (chartDerivativeZ T) * radialWirtingerBarZ s z := by
  intro z
  have hz : z ≠ 0 := fun h => ha (conjugateChartIso.injective (h.trans conjugateChartIso.map_zero.symm))
  have h := conjugateChartDerivative_radial_comp s ha T
  rw [conjugateChartDerivative_eq, conjugateChartDerivative_eq T,
    fderiv_radialGradientPower_eq_wirtingerPartsCLM s hz, wirtingerPartsCLM_comp] at h
  have h₁ := congrArg (fun D : ℂ →L[ℝ] ℂ => (D 1 + Complex.I * D Complex.I)/2) h
  simp only [wirtingerPartsCLM_apply, map_one, Complex.conj_I, smul_eq_mul] at h₁
  convert h₁ using 1 <;> ring_nf <;> simp [Complex.I_sq] <;> ring

end PLaplaceGenus

#print axioms PLaplaceGenus.fderiv_radialGradientPower_comp_inverse
#print axioms PLaplaceGenus.chartDerivativeZ_radial_comp
#print axioms PLaplaceGenus.chartDerivativeBarZ_radial_comp
