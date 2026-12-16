import FluxFrechet

namespace PLaplaceGenus

open Matrix

/-- The linearized density applied to the background covector is
the original flux vector times its degree of homogeneity. -/
theorem conductivity_mulVec_background (p : ℝ) {G : Mat₂} (hG : G.PosDef)
    {v : Covector} (hv : v ≠ 0) :
    conductivity p G v *ᵥ v = (p - 1) • fluxVector p G v := by
  let q := lengthSq G v
  let w := G⁻¹ *ᵥ v
  have hq : 0 < q := hG.inv.dotProduct_mulVec_pos hv
  have hdiv : (p - 2) / q * q = p - 2 := div_mul_cancel₀ _ hq.ne'
  have hrpow : Real.sqrt q ^ (p - 2) = q ^ ((p - 2) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le, show (1 / 2 : ℝ) * (p - 2) = (p - 2) / 2 by ring]
  unfold conductivity fluxVector
  rw [smul_mulVec, add_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_comm, op_smul_eq_smul]
  change (Real.sqrt G.det * Real.sqrt q ^ (p - 2)) •
    (w + ((p - 2) / q) • (q • w)) =
    (p - 1) • ((Real.sqrt G.det * q ^ ((p - 2) / 2)) • w)
  rw [smul_smul, hdiv, hrpow]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The pointwise homogeneity identity used to show that a noncritical
background satisfies its own linearized weak equation. -/
theorem conductivity_pair_background (p : ℝ) {G : Mat₂} (hG : G.PosDef)
    {v : Covector} (hv : v ≠ 0) (w : Covector) :
    w ⬝ᵥ conductivity p G v *ᵥ v = (p - 1) * fluxPair p G v w := by
  rw [conductivity_mulVec_background p hG hv, dotProduct_smul, smul_eq_mul, dotProduct_fluxVector]

#print axioms conductivity_pair_background

end PLaplaceGenus
