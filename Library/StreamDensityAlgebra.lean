import BeltramiDensity

/-!
# Stream covectors of a normalized density in isothermal coordinates

Reviewed from the unverified handoff patch `A1-handoff/StreamDensityFollowup.patch`.
These lemmas live in their own module so that the shared `BeltramiDensity`
module stays unchanged.
-/

open Matrix

namespace PLaplaceGenus

/-- In isothermal coordinates, the second coordinate potential is the
stream of the first for the original normalized density. -/
theorem streamCovector_eq_of_push_normalizedDensity {A P : Mat₂} (hP : P.det ≠ 0)
    (h : P.det⁻¹ • (P * A * Pᵀ) = 1) : P 1 = streamCovector A (P 0) := by
  have hp := congrArg (P.det • ·) h
  change P.det • (P.det⁻¹ • (P * A * Pᵀ)) = P.det • (1 : Mat₂) at hp
  rw [smul_smul, mul_inv_cancel₀ hP, one_smul, ← Matrix.mul_adjugate, mul_assoc] at hp
  have hAdj := congrArg (P⁻¹ * ·) hp
  simp only [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP), one_mul] at hAdj
  have hCol (i : Fin 2) : (A *ᵥ P 0) i = P.adjugate i 0 := by
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
      congrArg (fun B : Mat₂ => B i 0) hAdj
  ext i
  fin_cases i
  · simp [streamCovector, hCol, Matrix.adjugate_fin_two]
  · simp [streamCovector, hCol, Matrix.adjugate_fin_two]

/-- Applying the stream rotation of a determinant-one density twice gives
the negative covector. -/
theorem streamCovector_streamCovector {A : Mat₂} (hA : A.PosDef) (hdet : A.det = 1)
    (du : Covector) : streamCovector A (streamCovector A du) = -du := by
  have hsym : A 1 0 = A 0 1 := by
    simpa using congrArg (fun B : Mat₂ => B 0 1) hA.isHermitian.eq
  have hd : A 0 0 * A 1 1 - A 0 1 ^ 2 = 1 := by
    rw [← hdet, Matrix.det_fin_two, hsym]
    ring
  ext i
  fin_cases i <;> simp [streamCovector, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsym]
  · linear_combination -du 0 * hd
  · linear_combination -du 1 * hd

end PLaplaceGenus

#print axioms PLaplaceGenus.streamCovector_eq_of_push_normalizedDensity
#print axioms PLaplaceGenus.streamCovector_streamCovector
