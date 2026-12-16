import MetricSupport.Flux

namespace PLaplaceGenus

open Matrix

/-- Pointwise Hölder factorization of the flux, valid also at zero for
the singular range of exponents. -/
theorem abs_fluxPair_le {p : ℝ} (hp : 1 < p) {G : Mat₂} (hG : G.PosDef)
    (v h : Covector) :
    |fluxPair p G v h| ≤ Real.sqrt G.det *
      Real.sqrt (lengthSq G v) ^ (p - 1) * Real.sqrt (lengthSq G h) := by
  by_cases hv : v = 0
  · subst v
    simp [fluxPair, lengthSq, Real.zero_rpow (show p - 1 ≠ 0 by linarith)]
  have hq : 0 < lengthSq G v := by
    simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hv
  let normed := G⁻¹.toSeminormedAddCommGroup hG.inv.posSemidef
  let innerSpace := G⁻¹.toInnerProductSpace hG.inv.posSemidef
  have hn (w : Covector) : @norm Covector normed.toNorm w = Real.sqrt (lengthSq G w) := by
    rw [@norm_eq_sqrt_real_inner Covector normed innerSpace]
    change Real.sqrt ((G⁻¹ *ᵥ w) ⬝ᵥ star w) = _
    rw [dotProduct_comm]
    simp [lengthSq]
  have hcs : |h ⬝ᵥ G⁻¹ *ᵥ v| ≤ Real.sqrt (lengthSq G h) * Real.sqrt (lengthSq G v) := by
    have key := @abs_real_inner_le_norm Covector normed innerSpace h v
    rw [hn, hn] at key
    change |(G⁻¹ *ᵥ v) ⬝ᵥ star h| ≤ _ at key
    rw [dotProduct_comm] at key
    simpa using key
  let q := lengthSq G v
  have hfactor : q ^ ((p - 2) / 2) * Real.sqrt q = Real.sqrt q ^ (p - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq, ← Real.rpow_mul hq.le]
    congr 1
    ring
  unfold fluxPair
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hq.le _)]
  calc
    _ ≤ (Real.sqrt G.det * q ^ ((p - 2) / 2)) *
        (Real.sqrt (lengthSq G h) * Real.sqrt q) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = _ := by
      rw [show (Real.sqrt G.det * q ^ ((p - 2) / 2)) *
          (Real.sqrt (lengthSq G h) * Real.sqrt q) =
          Real.sqrt G.det * (q ^ ((p - 2) / 2) * Real.sqrt q) *
          Real.sqrt (lengthSq G h) by ring, hfactor]

end PLaplaceGenus
