import SurfacePiola

open Set Filter Matrix
open scoped ContDiff Topology

namespace PLaplaceGenus

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev coordinateBasis := EuclideanSpace.basisFun (Fin 2) ℝ

/-- The affine trial voltage obtained by composing a fixed covector with
the developing immersion. -/
def immersionAffineVoltage (F : Plane → Plane) (a : Covector) (q : Plane) : ℝ :=
  innerSL ℝ (WithLp.toLp 2 a) (F q)

theorem immersionAffineVoltage_covector {F : Plane → Plane} {q : Plane}
    (hF : DifferentiableAt ℝ F q) (a : Covector) :
    (fun i => fderiv ℝ (immersionAffineVoltage F a) q (coordinateBasis i)) =
      (euclideanJacobian (fderiv ℝ F q))ᵀ *ᵥ a := by
  let D := fderiv ℝ F q
  have h := (innerSL ℝ (WithLp.toLp 2 a)).hasFDerivAt.comp q hF.hasFDerivAt
  change HasFDerivAt (immersionAffineVoltage F a) _ q at h
  rw [h.fderiv, ← ofLp_adjoint_eq_transpose_mulVec D (WithLp.toLp 2 a)]
  funext i
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
    EuclideanSpace.inner_basisFun_real]

private theorem cancel_transpose_pullback {P G : Mat₂} (hP : IsUnit P.det) :
    P⁻¹ᵀ * (Pᵀ * G * P) * P⁻¹ = G := by
  have hleft : P⁻¹ᵀ * Pᵀ = 1 := by
    rw [← transpose_mul, P.mul_nonsing_inv hP, transpose_one]
  calc
    _ = (P⁻¹ᵀ * Pᵀ) * G * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
    _ = G := by rw [hleft, one_mul, P.mul_nonsing_inv hP, mul_one]

private theorem cancel_transpose_pullback_vec {P : Mat₂} (hP : IsUnit P.det) (a : Covector) :
    P⁻¹ᵀ *ᵥ (Pᵀ *ᵥ a) = a := by
  rw [mulVec_mulVec, ← transpose_mul, P.mul_nonsing_inv hP, transpose_one, one_mulVec]

/-- In an immersion chart the affine voltage has constant metric length. -/
theorem lengthSq_affine_pullback {P G : Mat₂} (hP : IsUnit P.det) (a : Covector) :
    lengthSq (Pᵀ * G * P) (Pᵀ *ᵥ a) = lengthSq G a := by
  have hInv : (Pᵀ * G * P)⁻¹ = P⁻¹ * G⁻¹ * P⁻¹ᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, Matrix.mul_assoc]
  unfold lengthSq
  rw [hInv, ← mulVec_mulVec, cancel_transpose_pullback_vec hP, ← mulVec_mulVec,
    dotProduct_comm (Pᵀ *ᵥ a), dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
    mulVec_mulVec, P.mul_nonsing_inv hP, one_mulVec, dotProduct_comm]

theorem fluxVector_affine_pullback {p : ℝ} (hp : 1 < p) {G P : Mat₂} (hG : G.PosDef) (hP : 0 < P.det)
    (a : Covector) :
    fluxVector p (Pᵀ * G * P) (Pᵀ *ᵥ a) = P.adjugate *ᵥ fluxVector p G a := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.ne'
  have hPG : (Pᵀ * G * P).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hG.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hu))
  have ha := fluxVector_change_coordinates hp hPG hP (Pᵀ *ᵥ a)
  rw [cancel_transpose_pullback hu, cancel_transpose_pullback_vec hu] at ha
  rw [ha, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hP.ne', one_smul]

/-- The coordinate flux of an affine voltage in the pullback flat metric. -/
def immersionAffineFlux (p : ℝ) (G : Mat₂) (a : Covector) (F : Plane → Plane) (q : Plane) : Plane :=
  let P := euclideanJacobian (fderiv ℝ F q)
  WithLp.toLp 2 (fluxVector p (Pᵀ * G * P) (Pᵀ *ᵥ a))

/-- The pullback flat flux is differentiable, as the adjugate of the
chart Jacobian acts on a constant flux vector. -/
theorem differentiableOn_immersionAffineFlux
    {p : ℝ} (hp : 1 < p) {G : Mat₂} (hG : G.PosDef) (a : Covector)
    {F : Plane → Plane} {s : Set Plane} (hs : IsOpen s) (hF : ContDiffOn ℝ 2 F s)
    (hdet : ∀ q ∈ s, 0 < (euclideanJacobian (fderiv ℝ F q)).det) :
    DifferentiableOn ℝ (immersionAffineFlux p G a F) s := by
  intro q hq
  let P (y : Plane) := euclideanJacobian (fderiv ℝ F y)
  have hD := ((hF q hq).contDiffAt (hs.mem_nhds hq)).fderiv_right (m := 1) (by norm_num)
  have hP (i j : Fin 2) : DifferentiableAt ℝ (fun y => P y i j) q := by
    have he (y : Plane) : P y i j = (fderiv ℝ F y (coordinateBasis j)) i := by
      change euclideanJacobian (fderiv ℝ F y) i j = _
      rw [euclideanJacobian, LinearMap.toMatrix_apply]
      rfl
    simp_rw [he]
    exact (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).differentiableAt.comp q
      ((ContinuousLinearMap.apply ℝ Plane (coordinateBasis j)).differentiableAt.comp q
        (hD.differentiableAt one_ne_zero))
  let C := fluxVector p G a
  have hA₀ (y : Plane) : ((P y).adjugate *ᵥ C) 0 = P y 1 1 * C 0 + (-P y 0 1) * C 1 := by
    rw [Matrix.adjugate_fin_two]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hA₁ (y : Plane) : ((P y).adjugate *ᵥ C) 1 = (-P y 1 0) * C 0 + P y 0 0 * C 1 := by
    rw [Matrix.adjugate_fin_two]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hA : DifferentiableAt ℝ (fun y : Plane => (P y).adjugate *ᵥ C) q := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · change DifferentiableAt ℝ (fun y => ((P y).adjugate *ᵥ C) 0) q
      simp_rw [hA₀]
      exact ((hP 1 1).mul_const (C 0)).add ((hP 0 1).neg.mul_const (C 1))
    · change DifferentiableAt ℝ (fun y => ((P y).adjugate *ᵥ C) 1) q
      simp_rw [hA₁]
      exact ((hP 1 0).neg.mul_const (C 0)).add ((hP 0 0).mul_const (C 1))
  have hAP := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.differentiableAt.comp q hA
  apply DifferentiableAt.differentiableWithinAt
  apply hAP.congr_of_eventuallyEq
  filter_upwards [hs.mem_nhds hq] with y hy
  exact congrArg (WithLp.toLp 2) (fluxVector_affine_pullback hp hG (hdet y hy) a)

/-- An affine voltage solves the equation in every immersion chart, for
every exponent and every constant positive definite reference matrix. -/
theorem coordinateDivergence_immersionAffineFlux_zero
    {p : ℝ} (hp : 1 < p) {G : Mat₂} (hG : G.PosDef) (a : Covector)
    {F : Plane → Plane} {s : Set Plane} (hs : IsOpen s) (hF : ContDiffOn ℝ 2 F s)
    (hdet : ∀ q ∈ s, 0 < (euclideanJacobian (fderiv ℝ F q)).det) :
    EqOn (coordinateDivergence (immersionAffineFlux p G a F)) 0 s := by
  intro q hq
  let W : Plane → Plane := fun _ => WithLp.toLp 2 (fluxVector p G a)
  have hW : coordinateDivergence W (F q) = 0 := by
    simp [coordinateDivergence_eq_sum, W]
  have hφ := (hF q hq).contDiffAt (hs.mem_nhds hq)
  have hflux : ∀ᶠ y in 𝓝 q, WithLp.ofLp (immersionAffineFlux p G a F y) =
        (euclideanJacobian (fderiv ℝ F y)).adjugate *ᵥ WithLp.ofLp (W (F y)) := by
    filter_upwards [hs.mem_nhds hq] with y hy
    exact fluxVector_affine_pullback hp hG (hdet y hy) a
  rw [coordinateDivergence_piola_pullback hφ (differentiableAt_const _) hflux, hW, mul_zero]
  rfl

end

end PLaplaceGenus

#print axioms PLaplaceGenus.immersionAffineVoltage_covector
#print axioms PLaplaceGenus.lengthSq_affine_pullback
#print axioms PLaplaceGenus.coordinateDivergence_immersionAffineFlux_zero
#print axioms PLaplaceGenus.differentiableOn_immersionAffineFlux
