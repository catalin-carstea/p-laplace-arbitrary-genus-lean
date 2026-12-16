import SmoothIsothermalChart
import SurfaceIsothermalTransition

/-!
# Gunning–Narasimhan E1, planar step: Cauchy–Riemann charts for a smooth `J`

Let `K z : ℂ →L[ℝ] ℂ` be a smooth field of real endomorphisms of the plane with
`K z ∘ K z = -1` (an almost complex structure on a disc). We produce a
homeomorphism `e : ℂ ≃ₜ ℂ`, smooth near the centre, with injective derivative and

  `De(z) (K z w) = i · De(z) w`        (Cauchy–Riemann equations for `K`).

The analysis is the checked A.1 result `exists_smooth_normalizedConductivityChart`
applied to the determinant-one conductivity `A = -(K · R)` where `R` is the matrix of
multiplication by `i`; if `K` is negatively oriented at the centre we use `-K` and
compose with complex conjugation.
-/

open Set Metric Matrix
open scoped ContDiff Matrix

noncomputable section

namespace PLaplaceGenus.ComplexAtlas

/-- Matrix of multiplication by `i` in the real basis `(1, i)`. -/
def rotI : Mat₂ := !![0, -1; 1, 0]

theorem rotI_mul_rotI : rotI * rotI = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotI]

/-- For every `2 × 2` matrix, `P R Pᵀ = det P • R`. -/
theorem mul_rotI_mul_transpose (P : Mat₂) : P * rotI * Pᵀ = P.det • rotI := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotI, det_fin_two, Matrix.mul_apply] <;> ring

theorem complexRealJacobian_injective : Function.Injective complexRealJacobian := by
  intro D D' h
  rw [complexRealJacobian_eq_toMatrix, complexRealJacobian_eq_toMatrix] at h
  exact ContinuousLinearMap.coe_injective ((LinearMap.toMatrix _ _).injective h)

theorem complexRealJacobian_I_smul (D : ℂ →L[ℝ] ℂ) :
    complexRealJacobian (Complex.I • D) = rotI * complexRealJacobian D := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [complexRealJacobian, rotI, Matrix.mul_apply]

/-- If `P` pushes the conductivity `-(K R)` of an almost complex structure `K` to the
identity density, then `P K = R P`. (No hypothesis on `K` is needed.) -/
theorem mul_eq_rotI_mul_of_push {P K : Mat₂} (hP : 0 < P.det)
    (h : P.det⁻¹ • (P * (-(K * rotI)) * Pᵀ) = 1) : P * K = rotI * P := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.ne'
  have h1 : P * (K * rotI) * Pᵀ = -(P.det • (1 : Mat₂)) := by
    have he := congrArg (P.det • ·) h
    simp only [smul_smul, mul_inv_cancel₀ hP.ne', one_smul] at he
    rw [← he]; simp
  set M := P * K * P⁻¹ with hM
  have h2 : P * (K * rotI) * Pᵀ = P.det • (M * rotI) := by
    have : P * (K * rotI) * Pᵀ = M * (P * rotI * Pᵀ) := by
      simp only [hM, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    rw [this, mul_rotI_mul_transpose, Matrix.mul_smul]
  have h3 : M * rotI = -1 := by
    rw [h2] at h1
    have := congrArg (P.det⁻¹ • ·) h1
    simp only [smul_smul, inv_mul_cancel₀ hP.ne', one_smul, smul_neg] at this
    simpa using this
  have h4 : M = rotI := by
    have : M * rotI * rotI = -rotI := by rw [h3]; simp
    rw [Matrix.mul_assoc, rotI_mul_rotI, Matrix.mul_neg, Matrix.mul_one, neg_inj] at this
    exact this
  calc P * K = M * P := by
        simp only [hM, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    _ = rotI * P := by rw [h4]

/-- The conductivity attached to a real endomorphism of the plane. -/
def crConductivity (L : ℂ →L[ℝ] ℂ) : Mat₂ :=
  !![-(L Complex.I).re, (L 1).re; -(L Complex.I).im, (L 1).im]

theorem crConductivity_eq (L : ℂ →L[ℝ] ℂ) :
    crConductivity L = -(complexRealJacobian L * rotI) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [crConductivity, complexRealJacobian, rotI]

theorem complexRealJacobian_sq {L : ℂ →L[ℝ] ℂ} (hL : ∀ w, L (L w) = -w) :
    complexRealJacobian L * complexRealJacobian L = -1 := by
  have h : L.comp L = -ContinuousLinearMap.id ℝ ℂ := by ext w; simp [hL]
  have h' := congrArg complexRealJacobian h
  rw [complexRealJacobian_comp] at h'
  rw [h']
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexRealJacobian]

/-- Entries of an almost complex structure of the plane. -/
theorem crEntries {L : ℂ →L[ℝ] ℂ} (hL : ∀ w, L (L w) = -w) :
    (L 1).re * (L 1).re + (L Complex.I).re * (L 1).im = -1 ∧
      (L 1).im * ((L 1).re + (L Complex.I).im) = 0 := by
  have h := complexRealJacobian_sq hL
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  simp [complexRealJacobian, Matrix.mul_apply] at h00 h10
  exact ⟨by linarith, by linarith⟩

theorem crConductivity_posDef {L : ℂ →L[ℝ] ℂ} (hL : ∀ w, L (L w) = -w)
    (hpos : 0 < (L 1).im) : (crConductivity L).PosDef ∧ (crConductivity L).det = 1 := by
  obtain ⟨h1, h2⟩ := crEntries hL
  set a := (L 1).re
  set b := (L Complex.I).re
  set c := (L 1).im
  set d := (L Complex.I).im
  have hd : d = -a := by
    have : a + d = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hpos.ne'
      · exact h
    linarith
  have hC : crConductivity L = !![-b, a; a, c] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [crConductivity, a, b, c, d, hd]
  rw [hC]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
        cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
      have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hx (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
      have key : c * (x 0 * (-b * x 0 + a * x 1) + x 1 * (a * x 0 + c * x 1)) =
          (a * x 0 + c * x 1) ^ 2 + x 0 ^ 2 := by
        have : -b * c = 1 + a * a := by linarith
        linear_combination (x 0 ^ 2) * this
      have hpos' : 0 < (a * x 0 + c * x 1) ^ 2 + x 0 ^ 2 := by
        rcases hx' with h | h
        · have := pow_pos (abs_pos.mpr h) 2
          rw [sq_abs] at this
          nlinarith [sq_nonneg (a * x 0 + c * x 1)]
        · by_cases h0 : x 0 = 0
          · have : c * x 1 ≠ 0 := mul_ne_zero hpos.ne' h
            have := pow_pos (abs_pos.mpr this) 2
            rw [sq_abs] at this
            simp [h0]; nlinarith
          · have := pow_pos (abs_pos.mpr h0) 2
            rw [sq_abs] at this
            nlinarith [sq_nonneg (a * x 0 + c * x 1)]
      rw [← key] at hpos'
      exact pos_of_mul_pos_right hpos' hpos.le
  · rw [det_fin_two_of]
    linarith

theorem contDiffOn_crConductivity {K : ℂ → ℂ →L[ℝ] ℂ} {s : Set ℂ}
    (hK : ContDiffOn ℝ ∞ K s) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => crConductivity (K z) i j) s := by
  have hap (w : ℂ) : ContDiffOn ℝ ∞ (fun z => K z w) s := hK.clm_apply contDiffOn_const
  have hre (w : ℂ) : ContDiffOn ℝ ∞ (fun z => (K z w).re) s :=
    Complex.reCLM.contDiff.comp_contDiffOn (hap w)
  have him (w : ℂ) : ContDiffOn ℝ ∞ (fun z => (K z w).im) s :=
    Complex.imCLM.contDiff.comp_contDiffOn (hap w)
  fin_cases i <;> fin_cases j
  · simpa [crConductivity] using (hre Complex.I).neg
  · simpa [crConductivity] using hre 1
  · simpa [crConductivity] using (him Complex.I).neg
  · simpa [crConductivity] using him 1

/-- **Positively oriented case.** -/
theorem exists_crChart_planar_of_pos {K : ℂ → ℂ →L[ℝ] ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hK : ContDiffOn ℝ ∞ K (ball c r)) (hsq : ∀ z ∈ ball c r, ∀ w, K z (K z w) = -w)
    (hpos : ∀ z ∈ ball c r, 0 < (K z 1).im) :
    ∃ s > 0, s ≤ r ∧ ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
      ContDiffOn ℝ ∞ e (ball c s) ∧ ∀ z ∈ ball c s,
        Function.Injective (fderiv ℝ e z) ∧
          ∀ w, fderiv ℝ e z (K z w) = Complex.I * fderiv ℝ e z w := by
  obtain ⟨s, hs, hsr, e, he, he', heS, hE⟩ := exists_smooth_normalizedConductivityChart hr
    (A := fun z => crConductivity (K z)) (contDiffOn_crConductivity hK)
    (fun z hz => (crConductivity_posDef (hsq z hz) (hpos z hz)).1)
    (fun z hz => (crConductivity_posDef (hsq z hz) (hpos z hz)).2)
  refine ⟨s, hs, hsr, e, he, he', heS, fun z hz => ?_⟩
  have hzr : z ∈ ball c r := ball_subset_ball hsr hz
  obtain ⟨hP, hP'⟩ := hE z hz
  set D := fderiv ℝ e z
  have hD : LinearMap.det (D : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, ← complexRealJacobian_eq_toMatrix]
    exact hP.ne'
  refine ⟨fun x y hxy => (LinearMap.equivOfDetNeZero _ hD).injective hxy, ?_⟩
  have hmat := mul_eq_rotI_mul_of_push hP
    (by rw [← crConductivity_eq]; exact hP')
  rw [← complexRealJacobian_comp, ← complexRealJacobian_I_smul] at hmat
  have h := complexRealJacobian_injective hmat
  intro w
  have := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) h
  simpa using this

/-- **Planar Cauchy–Riemann charts.** Near every point, a smooth almost complex
structure of the plane has a smooth chart with injective derivative satisfying the
Cauchy–Riemann equations for it. -/
theorem exists_crChart_planar {K : ℂ → ℂ →L[ℝ] ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hK : ContDiffOn ℝ ∞ K (ball c r)) (hsq : ∀ z ∈ ball c r, ∀ w, K z (K z w) = -w) :
    ∃ s > 0, s ≤ r ∧ ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
      ContDiffOn ℝ ∞ e (ball c s) ∧ ∀ z ∈ ball c s,
        Function.Injective (fderiv ℝ e z) ∧
          ∀ w, fderiv ℝ e z (K z w) = Complex.I * fderiv ℝ e z w := by
  have hcr : c ∈ ball c r := mem_ball_self hr
  have hcont : ContinuousAt (fun z => (K z 1).im) c :=
    (Complex.imCLM.continuous.comp_continuousOn
      (hK.continuousOn.clm_apply continuousOn_const)).continuousAt (isOpen_ball.mem_nhds hcr)
  have hne : (K c 1).im ≠ 0 := by
    intro h0
    have h1 : K c 1 = ((K c 1).re : ℂ) := Complex.ext rfl (by simp [h0])
    have h2 := hsq c hcr 1
    have h3 : K c ((K c 1).re : ℂ) = (K c 1).re • K c 1 := by
      rw [← map_smul, Complex.real_smul, mul_one]
    rw [h1, h3, h1] at h2
    have := congrArg Complex.re h2
    simp at this
    nlinarith [sq_nonneg (K c 1).re]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- negatively oriented: use `-K` and conjugate
    obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hcont.eventually (gt_mem_nhds hneg))
    set r₁ := min r r'
    have hr₁ : 0 < r₁ := lt_min hr hr'
    have hsub : ball c r₁ ⊆ ball c r := ball_subset_ball (min_le_left _ _)
    obtain ⟨s, hs, hsr, e, he, he', heS, hE⟩ := exists_crChart_planar_of_pos hr₁
      (K := fun z => -K z) ((hK.mono hsub).neg)
      (fun z hz w => by simp [hsq z (hsub hz)])
      (fun z hz => by
        have := hball z (ball_subset_ball (min_le_right _ _) hz)
        simp; linarith)
    let σ : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
    refine ⟨s, hs, hsr.trans (min_le_left _ _), e.trans σ, ?_, ?_, ?_, fun z hz => ?_⟩
    · exact Complex.conjCLE.contDiff.comp he
    · exact he'.comp Complex.conjCLE.symm.contDiff
    · exact Complex.conjCLE.contDiff.comp_contDiffOn heS
    · have hd : fderiv ℝ (e.trans σ) z = Complex.conjCLE.toContinuousLinearMap.comp
          (fderiv ℝ e z) := by
        have hez : DifferentiableAt ℝ e z := he.differentiable (by norm_num) z
        exact (Complex.conjCLE.hasFDerivAt.comp z hez.hasFDerivAt).fderiv
      obtain ⟨hinj, hcr⟩ := hE z hz
      rw [hd]
      refine ⟨Complex.conjCLE.injective.comp hinj, fun w => ?_⟩
      have := hcr w
      simp only [neg_apply, map_neg] at this
      have h' : fderiv ℝ e z (K z w) = -(Complex.I * fderiv ℝ e z w) := by
        rw [← this, neg_neg]
      simp [h', map_mul]
  · obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hcont.eventually (lt_mem_nhds hpos))
    set r₁ := min r r'
    have hr₁ : 0 < r₁ := lt_min hr hr'
    have hsub : ball c r₁ ⊆ ball c r := ball_subset_ball (min_le_left _ _)
    obtain ⟨s, hs, hsr, e, he, he', heS, hE⟩ := exists_crChart_planar_of_pos hr₁
      (hK.mono hsub) (fun z hz => hsq z (hsub hz))
      (fun z hz => hball z (ball_subset_ball (min_le_right _ _) hz))
    exact ⟨s, hs, hsr.trans (min_le_left _ _), e, he, he', heS, hE⟩

end PLaplaceGenus.ComplexAtlas

#print axioms PLaplaceGenus.ComplexAtlas.exists_crChart_planar
