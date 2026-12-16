import MetricSupport.Reconstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section

namespace PLaplaceGenus

open Matrix

/-- The coordinate flux density at a covector, evaluated on a test covector. -/
def fluxPair (p : ℝ) (G : Mat₂) (v k : Covector) : ℝ :=
  Real.sqrt G.det * lengthSq G v ^ ((p - 2) / 2) * (k ⬝ᵥ G⁻¹ *ᵥ v)

/-- The directional derivative of the squared metric length of a covector. -/
theorem hasDerivAt_lengthSq {G : Mat₂} (hG : G.PosDef) (v h : Covector) :
    HasDerivAt (fun t : ℝ => lengthSq G (v + t • h)) (2 * (h ⬝ᵥ G⁻¹ *ᵥ v)) 0 := by
  let q := lengthSq G v
  let b := h ⬝ᵥ G⁻¹ *ᵥ v
  let d := lengthSq G h
  have hsym : (G⁻¹)ᵀ = G⁻¹ := by simpa using hG.inv.isHermitian.eq
  have hcross : v ⬝ᵥ G⁻¹ *ᵥ h = b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have hline (t : ℝ) : lengthSq G (v + t • h) = q + t * (2 * b) + t ^ 2 * d := by
    simp only [lengthSq, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
    dsimp only [q, b, d, lengthSq]
    ring
  have hid := hasDerivAt_id (0 : ℝ)
  change HasDerivAt _ (2 * b) 0
  simp_rw [hline]
  simpa [Pi.add_def] using (((hasDerivAt_const 0 q).add (hid.mul_const (2 * b))).add
    ((hid.pow 2).mul_const d))

/-- Differentiating the pointwise flux along any direction gives the
conductivity pairing from Section 4, for every nonzero background covector. -/
theorem hasDerivAt_fluxPair (p : ℝ) {G : Mat₂} (hG : G.PosDef)
    {v : Covector} (hv : v ≠ 0) (h k : Covector) :
    HasDerivAt (fun t : ℝ => fluxPair p G (v + t • h) k)
      (k ⬝ᵥ conductivity p G v *ᵥ h) 0 := by
  let q := lengthSq G v
  let b := h ⬝ᵥ G⁻¹ *ᵥ v
  let e := (p - 2) / 2
  have hq : 0 < q := by simpa [q, lengthSq] using hG.inv.dotProduct_mulVec_pos hv
  have hid := hasDerivAt_id (0 : ℝ)
  have hdq := hasDerivAt_lengthSq hG v h
  have hdk : HasDerivAt (fun t : ℝ => k ⬝ᵥ G⁻¹ *ᵥ (v + t • h)) (k ⬝ᵥ G⁻¹ *ᵥ h) 0 := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    simpa [Pi.add_def] using (hasDerivAt_const 0 (k ⬝ᵥ G⁻¹ *ᵥ v)).add (hid.mul_const (k ⬝ᵥ G⁻¹ *ᵥ h))
  have hdPow := hdq.rpow_const (p := e) (Or.inl (by simpa using hq.ne'))
  have hdFlux := (hdPow.const_mul (Real.sqrt G.det)).mul hdk
  change HasDerivAt (fun t : ℝ => Real.sqrt G.det * lengthSq G (v + t • h) ^ e *
    (k ⬝ᵥ G⁻¹ *ᵥ (v + t • h))) _ 0
  convert! hdFlux using 1
  simp only [zero_smul, add_zero, conductivity, smul_mulVec, add_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (G⁻¹ *ᵥ v) h]
  change Real.sqrt G.det * Real.sqrt q ^ (p - 2) *
      ((k ⬝ᵥ G⁻¹ *ᵥ h) + (p - 2) / q * (b * (k ⬝ᵥ G⁻¹ *ᵥ v))) = _
  rw [Real.sqrt_eq_rpow q, ← Real.rpow_mul hq.le, show 1 / 2 * (p - 2) = e by dsimp [e]; ring]
  change _ = Real.sqrt G.det * (2 * b * e * q ^ (e - 1)) * (k ⬝ᵥ G⁻¹ *ᵥ v) +
    (Real.sqrt G.det * q ^ e) * (k ⬝ᵥ G⁻¹ *ᵥ h)
  rw [Real.rpow_sub_one hq.ne']
  dsimp only [e]
  ring

end PLaplaceGenus
