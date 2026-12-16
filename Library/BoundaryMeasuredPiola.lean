import ChartFluxMovingFrameSign

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 1200000 in
/-- The normal flux density and the tangential covector on the
developing image of an oriented flat face have the same speed correction.
Here `speed` is the speed in the original face coordinate, and `ω` is the
density relative to the circle parameter. -/
theorem boundaryMeasured_piola_frame_read
    {P : Mat₂} (hP : 0 < P.det) (b : OrthonormalBasis (Fin 2) ℝ E)
    {ℓ speed ω : ℝ} (hℓ : 0 < ℓ)
    (hn : WithLp.ofLp (b 0) = ![-P 1 1 / ℓ, P 0 1 / ℓ])
    (ht : WithLp.ofLp (b 1) = ![-P 0 1 / ℓ, -P 1 1 / ℓ])
    (v J : E) :
    let v' : E := WithLp.toLp 2 (P⁻¹ᵀ *ᵥ WithLp.ofLp v)
    let J' : E := WithLp.toLp 2 (P.det⁻¹ • (P *ᵥ WithLp.ofLp J))
    (-speed * J 0 / ω = (speed * ℓ / ω) * ⟪b 0, J'⟫_ℝ) ∧
      (-speed * v 1 / ω = (speed * ℓ / ω) * ⟪b 1, v'⟫_ℝ) := by
  intro v' J'
  have hcancel : Pᵀ *ᵥ (P⁻¹ᵀ *ᵥ WithLp.ofLp v) = WithLp.ofLp v := by
    rw [mulVec_mulVec, ← transpose_mul, P.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hP.ne'),
      transpose_one, one_mulVec]
  have hnormal : ⟪b 0, J'⟫_ℝ = -J 0 / ℓ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change WithLp.ofLp (b 0) ⬝ᵥ (P.det⁻¹ • (P *ᵥ WithLp.ofLp J)) = _
    rw [hn, dotProduct_smul, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.det_fin_two]
    field_simp [hℓ.ne', show P 0 0 * P 1 1 - P 0 1 * P 1 0 ≠ 0 by
      simpa only [Matrix.det_fin_two] using hP.ne']
    ring
  have htangent : ⟪b 1, v'⟫_ℝ = -v 1 / ℓ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change WithLp.ofLp (b 1) ⬝ᵥ (P⁻¹ᵀ *ᵥ WithLp.ofLp v) = _
    rw [ht]
    let W := P⁻¹ᵀ *ᵥ WithLp.ofLp v
    change (![-P 0 1 / ℓ, -P 1 1 / ℓ] : Fin 2 → ℝ) ⬝ᵥ W = -v 1 / ℓ
    have he := congrFun hcancel 1
    change (Pᵀ *ᵥ W) 1 = v 1 at he
    have he' : P 0 1 * W 0 + P 1 1 * W 1 = v 1 := by
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply] using he
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ = -(P 0 1 * W 0 + P 1 1 * W 1) / ℓ := by ring
      _ = _ := congrArg (fun x => -x / ℓ) he'
  rw [hnormal, htangent]
  constructor <;> field_simp [hℓ.ne']

/-- The identified weak readings give the precise pointwise sign used in
the straight-line boundary winding homotopy. -/
theorem boundaryMeasured_piola_homotopy_sign
    {P : Mat₂} (hP : 0 < P.det) (b : OrthonormalBasis (Fin 2) ℝ E)
    {v J : E} (hpos : 0 < ⟪v, J⟫_ℝ) {s : ℝ} (hs : 0 < s)
    {j d : ℝ}
    (hj : j = s * ⟪b 0, (WithLp.toLp 2 (P.det⁻¹ • (P *ᵥ WithLp.ofLp J)) : E)⟫_ℝ)
    (hd : d = s * ⟪b 1, (WithLp.toLp 2 (P⁻¹ᵀ *ᵥ WithLp.ofLp v) : E)⟫_ℝ) :
    0 < d * ⟪b 1, (WithLp.toLp 2 (P⁻¹ᵀ *ᵥ WithLp.ofLp v) : E)⟫_ℝ ∨
      0 < j * ⟪b 0, (WithLp.toLp 2 (P⁻¹ᵀ *ᵥ WithLp.ofLp v) : E)⟫_ℝ := by
  rw [hj, hd]
  rcases chartFlux_moving_frame_sign_of_piola hP b hpos with hT | hN
  · exact Or.inl (by rw [mul_assoc]; exact mul_pos hs (mul_self_pos.mpr hT))
  · exact Or.inr (by rw [mul_assoc]; exact mul_pos hs hN)

end PLaplaceGenus

#print axioms PLaplaceGenus.boundaryMeasured_piola_frame_read
#print axioms PLaplaceGenus.boundaryMeasured_piola_homotopy_sign
