import WeightedChartPCell

open Matrix InnerProductSpace
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-- Positive covector-current pairing gives the measured sign in any
orthonormal normal-tangent frame. -/
theorem moving_frame_normal_sign_of_pos_inner
    (b : OrthonormalBasis (Fin 2) ℝ E) {v J : E} (hP : 0 < ⟪v, J⟫_ℝ) :
    ⟪b 1, v⟫_ℝ ≠ 0 ∨ 0 < ⟪b 0, J⟫_ℝ * ⟪b 0, v⟫_ℝ := by
  by_cases ht : ⟪b 1, v⟫_ℝ = 0
  · right
    have hV : v = ⟪b 0, v⟫_ℝ • b 0 := by
      simpa only [Fin.sum_univ_two, OrthonormalBasis.repr_apply_apply, ht, zero_smul, add_zero] using
        (b.sum_repr v).symm
    have he := congrArg (fun x => ⟪x, J⟫_ℝ) hV
    change ⟪v, J⟫_ℝ = ⟪⟪b 0, v⟫_ℝ • b 0, J⟫_ℝ at he
    rw [real_inner_smul_left, mul_comm] at he
    exact he ▸ hP
  · exact Or.inl ht

/-- The actual positive-definite weighted p-current pairs positively
with a nonzero gradient. -/
theorem pChartFlux_inner_pos {A : Mat₂} (hA : A.PosDef) (p : ℝ) {v : E} (hv : v ≠ 0) :
    0 < ⟪v, WithLp.toLp 2 (pChartFlux p A (WithLp.ofLp v))⟫_ℝ := by
  have hv' : WithLp.ofLp v ≠ 0 := fun hz => hv (WithLp.ofLp_injective 2 hz)
  have hQ := hA.dotProduct_mulVec_pos hv'
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change 0 < pChartFlux p A (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v
  rw [pChartFlux, smul_dotProduct, smul_eq_mul, dotProduct_comm (A *ᵥ WithLp.ofLp v)]
  exact mul_pos (Real.rpow_pos_of_pos hQ _) hQ

/-- In any orthonormal normal-tangent frame, the nonzero gradient and
its actual weighted current have matching normal signs at tangent zero. -/
theorem pChartFlux_moving_frame_normal_sign {A : Mat₂} (hA : A.PosDef) (p : ℝ)
    (b : OrthonormalBasis (Fin 2) ℝ E) {v : E} (hv : v ≠ 0) :
    ⟪b 1, v⟫_ℝ ≠ 0 ∨
      0 < ⟪b 0, WithLp.toLp 2 (pChartFlux p A (WithLp.ofLp v))⟫_ℝ * ⟪b 0, v⟫_ℝ :=
  moving_frame_normal_sign_of_pos_inner b (pChartFlux_inner_pos hA p hv)

/-- The same measured sign survives an orientation-preserving
developing-coordinate change. The covector transforms contragrediently,
and the current transforms as a vector density. -/
theorem chartFlux_moving_frame_sign_of_piola
    {P : Mat₂} (hP : 0 < P.det) (b : OrthonormalBasis (Fin 2) ℝ E)
    {v J : E} (hpos : 0 < ⟪v, J⟫_ℝ) :
    let v' : E := WithLp.toLp 2 (P⁻¹ᵀ *ᵥ WithLp.ofLp v)
    let J' : E := WithLp.toLp 2 (P.det⁻¹ • (P *ᵥ WithLp.ofLp J))
    ⟪b 1, v'⟫_ℝ ≠ 0 ∨ 0 < ⟪b 0, J'⟫_ℝ * ⟪b 0, v'⟫_ℝ := by
  intro v' J'
  apply moving_frame_normal_sign_of_pos_inner b
  have hB : 0 < WithLp.ofLp v ⬝ᵥ WithLp.ofLp J := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hpos
    exact hpos
  have hInv : Pᵀ *ᵥ (P⁻¹ᵀ *ᵥ WithLp.ofLp v) = WithLp.ofLp v := by
    have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.ne'
    rw [mulVec_mulVec, ← transpose_mul, P.nonsing_inv_mul hu, transpose_one, one_mulVec]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  change 0 < (P⁻¹ᵀ *ᵥ WithLp.ofLp v) ⬝ᵥ (P.det⁻¹ • (P *ᵥ WithLp.ofLp J))
  rw [dotProduct_smul, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose, hInv]
  exact mul_pos (inv_pos.mpr hP) hB

end PLaplaceGenus

#print axioms PLaplaceGenus.pChartFlux_moving_frame_normal_sign
#print axioms PLaplaceGenus.moving_frame_normal_sign_of_pos_inner
#print axioms PLaplaceGenus.chartFlux_moving_frame_sign_of_piola
