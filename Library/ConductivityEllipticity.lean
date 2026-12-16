import MetricSupport.Flux

noncomputable section

namespace PLaplaceGenus

open Matrix

/-- The linearized conductivity controls the inverse-metric quadratic form. -/
theorem conductivity_coercive (p : ℝ) {G : Mat₂} (hG : G.PosDef)
    {v : Covector} (hv : v ≠ 0) (h : Covector) :
    (Real.sqrt G.det * Real.sqrt (lengthSq G v) ^ (p - 2)) *
        (min 1 (p - 1) * lengthSq G h) ≤
      h ⬝ᵥ conductivity p G v *ᵥ h := by
  let q := lengthSq G v
  let d := lengthSq G h
  let b := h ⬝ᵥ G⁻¹ *ᵥ v
  have hq : 0 < q := by simpa [q, lengthSq] using hG.inv.dotProduct_mulVec_pos hv
  have hd : 0 ≤ d := by
    simpa [d, lengthSq] using hG.inv.posSemidef.dotProduct_mulVec_nonneg h
  let normed := G⁻¹.toSeminormedAddCommGroup hG.inv.posSemidef
  let innerSpace := G⁻¹.toInnerProductSpace hG.inv.posSemidef
  have hn (w : Covector) : @norm Covector normed.toNorm w = Real.sqrt (lengthSq G w) := by
    rw [@norm_eq_sqrt_real_inner Covector normed innerSpace]
    change Real.sqrt ((G⁻¹ *ᵥ w) ⬝ᵥ star w) = _
    rw [dotProduct_comm]
    simp [lengthSq]
  have hcs : |b| ≤ Real.sqrt d * Real.sqrt q := by
    have hinner := @abs_real_inner_le_norm Covector normed innerSpace h v
    rw [hn, hn] at hinner
    change |(G⁻¹ *ᵥ v) ⬝ᵥ star h| ≤ _ at hinner
    rw [dotProduct_comm] at hinner
    simpa [b, d, q] using hinner
  have hbsq : b ^ 2 ≤ d * q := by
    have hs := pow_le_pow_left₀ (abs_nonneg b) hcs 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt hd, Real.sq_sqrt hq.le] at hs
  have hratio : b ^ 2 / q ≤ d := (div_le_iff₀ hq).mpr hbsq
  have hlower : min 1 (p - 1) * d ≤ d + (p - 2) * (b ^ 2 / q) := by
    by_cases hp : 2 ≤ p
    · rw [min_eq_left (by linarith : 1 ≤ p - 1), one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp)
        (div_nonneg (sq_nonneg b) hq.le))
    · rw [min_eq_right (by linarith : p - 1 ≤ 1)]
      have hm := mul_le_mul_of_nonpos_left hratio (by linarith : p - 2 ≤ 0)
      linarith only [hm]
  simp only [conductivity, smul_mulVec, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (G⁻¹ *ᵥ v) h]
  change Real.sqrt G.det * Real.sqrt q ^ (p - 2) * (min 1 (p - 1) * d) ≤
    Real.sqrt G.det * Real.sqrt q ^ (p - 2) * (d + (p - 2) / q * (b * b))
  rw [show (p - 2) / q * (b * b) = (p - 2) * (b ^ 2 / q) by ring]
  exact mul_le_mul_of_nonneg_left hlower (by positivity)

/-- The linearized conductivity is positive definite away from zero covectors. -/
theorem conductivity_posDef {p : ℝ} (hp : 1 < p) {G : Mat₂} (hG : G.PosDef)
    {v : Covector} (hv : v ≠ 0) : (conductivity p G v).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · have hsym : (G⁻¹)ᵀ = G⁻¹ := by simpa using hG.inv.isHermitian.eq
    have hentry (i j : Fin 2) : G⁻¹ j i = G⁻¹ i j :=
      congrArg (fun M : Mat₂ => M i j) hsym
    ext i j
    simp only [conjTranspose_apply, star_trivial, conductivity, Matrix.smul_apply,
      Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    rw [hentry i j, mul_comm ((G⁻¹ *ᵥ v) j) ((G⁻¹ *ᵥ v) i)]
  · intro h hh
    have hq : 0 < lengthSq G v := by simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hv
    have hd : 0 < lengthSq G h := by simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hh
    have hs : 0 < Real.sqrt G.det * Real.sqrt (lengthSq G v) ^ (p - 2) :=
      mul_pos (Real.sqrt_pos.mpr hG.det_pos) (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hq) _)
    have hm : 0 < min 1 (p - 1) := lt_min (by norm_num) (sub_pos.mpr hp)
    simpa only [star_trivial] using lt_of_lt_of_le (mul_pos hs (mul_pos hm hd))
      (conductivity_coercive p hG hv h)

end PLaplaceGenus
