import FlatImmersionAffine

noncomputable section

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

open Set Filter Matrix
open scoped ContDiff Topology Matrix

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- In arbitrary developing coordinates the flux uses the absolute Jacobian
of the flat pullback. Its relation with the adjugate includes the orientation
sign of the developing map. -/
theorem fluxVector_affine_pullback_abs (p : ℝ) (G P : Mat₂) (hP : P.det ≠ 0) (b : Covector) :
    fluxVector p (Pᵀ * G * P) (Pᵀ *ᵥ b) =
      (|P.det| * P.det⁻¹) • (P.adjugate *ᵥ fluxVector p G b) := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hInv : (Pᵀ * G * P)⁻¹ = P⁻¹ * G⁻¹ * P⁻¹ᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, Matrix.mul_assoc]
  have hc : P⁻¹ᵀ *ᵥ (Pᵀ *ᵥ b) = b := by
    rw [mulVec_mulVec, ← transpose_mul, P.mul_nonsing_inv hu, transpose_one, one_mulVec]
  have hvec : (Pᵀ * G * P)⁻¹ *ᵥ (Pᵀ *ᵥ b) =
      P.det⁻¹ • (P.adjugate *ᵥ (G⁻¹ *ᵥ b)) := by
    rw [hInv, ← mulVec_mulVec, hc, ← mulVec_mulVec, Matrix.inv_def P, Ring.inverse_eq_inv,
      Matrix.smul_mulVec]
  have hd : (Pᵀ * G * P).det = P.det ^ 2 * G.det := by
    simp only [Matrix.det_mul, Matrix.det_transpose]
    ring
  have hs : Real.sqrt (Pᵀ * G * P).det = |P.det| * Real.sqrt G.det := by
    rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [fluxVector, hvec, hs, lengthSq_affine_pullback hu, fluxVector, Matrix.mulVec_smul]
  simp only [smul_smul]
  congr 1
  ring

theorem continuous_euclideanJacobian_flatAffine :
    Continuous (euclideanJacobian : (E →L[ℝ] E) → Mat₂) := by
  apply continuous_matrix
  intro i j
  have he (T : E →L[ℝ] E) : euclideanJacobian T i j = (T (e j)) i := by
    rw [euclideanJacobian, LinearMap.toMatrix_apply]
    rfl
  simp only [he]
  exact (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp
    (ContinuousLinearMap.apply ℝ E (e j)).continuous

/-- The affine flat solution satisfies the same strong equation on sheets of
either orientation. The sign is locally constant where the differential is
invertible. -/
theorem coordinateDivergence_immersionAffineFlux_zero_of_det_ne_zero
    (p : ℝ) (G : Mat₂) (b : Covector)
    {F : E → E} {S : Set E} (hS : IsOpen S) (hF : ContDiffOn ℝ 2 F S)
    (hdet : ∀ x ∈ S, (euclideanJacobian (fderiv ℝ F x)).det ≠ 0) :
    EqOn (coordinateDivergence (immersionAffineFlux p G b F)) 0 S := by
  intro q hq
  let P (x : E) := euclideanJacobian (fderiv ℝ F x)
  have hφ := (hF q hq).contDiffAt (hS.mem_nhds hq)
  have hP : ContinuousAt (fun x => (P x).det) q :=
    (continuous_id.matrix_det.continuousAt (x := P q)).comp
      (continuous_euclideanJacobian_flatAffine.continuousAt.comp
        (hφ.fderiv_right (m := 1) (by norm_num)).continuousAt)
  have hsign : ∃ sgn : ℝ, ∀ᶠ y in 𝓝 q, |(P y).det| * (P y).det⁻¹ = sgn := by
    rcases lt_or_gt_of_ne (hdet q hq) with hn | hp
    · refine ⟨-1, ?_⟩
      filter_upwards [hP.eventually (gt_mem_nhds hn)] with y hy
      change (P y).det < 0 at hy
      rw [abs_of_neg hy, neg_mul, mul_inv_cancel₀ hy.ne]
    · refine ⟨1, ?_⟩
      filter_upwards [hP.eventually (lt_mem_nhds hp)] with y hy
      change 0 < (P y).det at hy
      rw [abs_of_pos hy, mul_inv_cancel₀ hy.ne']
  obtain ⟨sgn, hsgn⟩ := hsign
  let W : E → E := fun _ => WithLp.toLp 2 (sgn • fluxVector p G b)
  have hW : coordinateDivergence W (F q) = 0 := by simp [coordinateDivergence_eq_sum, W]
  have hflux : ∀ᶠ y in 𝓝 q, WithLp.ofLp (immersionAffineFlux p G b F y) =
      (P y).adjugate *ᵥ WithLp.ofLp (W (F y)) := by
    filter_upwards [hS.mem_nhds hq, hsgn] with y hy hsign
    change fluxVector p ((P y)ᵀ * G * P y) ((P y)ᵀ *ᵥ b) =
      (P y).adjugate *ᵥ (sgn • fluxVector p G b)
    rw [fluxVector_affine_pullback_abs p G (P y) (hdet y hy), hsign, Matrix.mulVec_smul]
  rw [coordinateDivergence_piola_pullback hφ (differentiableAt_const _) hflux, hW, mul_zero]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.fluxVector_affine_pullback_abs
#print axioms PLaplaceGenus.coordinateDivergence_immersionAffineFlux_zero_of_det_ne_zero
