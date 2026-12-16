import FluxVectorContinuity
import ConductivityEllipticity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Matrix Set Filter TopologicalSpace
open scoped ContDiff

noncomputable section

namespace PLaplaceGenus

/-- The weighted metric-density factor is absorbed into the coefficient
of the manuscript's planar divergence-form equation. -/
def weightedPChartMatrix (p σ : ℝ) (G : Mat₂) : Mat₂ :=
  (σ * Real.sqrt G.det) ^ (2 / p) • G⁻¹

def pChartFlux (p : ℝ) (A : Mat₂) (v : Covector) : Covector :=
  (v ⬝ᵥ A *ᵥ v) ^ ((p - 2) / 2) • (A *ᵥ v)

theorem weightedPChartMatrix_posDef (p : ℝ) {σ : ℝ} {G : Mat₂}
    (hσ : 0 < σ) (hG : G.PosDef) : (weightedPChartMatrix p σ G).PosDef :=
  hG.inv.smul (Real.rpow_pos_of_pos (mul_pos hσ (Real.sqrt_pos.2 hG.det_pos)) _)

theorem pChartFlux_weightedPChartMatrix {p σ : ℝ} (hp : 1 < p) (hσ : 0 < σ)
    {G : Mat₂} (hG : G.PosDef) (v : Covector) :
    pChartFlux p (weightedPChartMatrix p σ G) v = σ • fluxVector p G v := by
  let s := σ * Real.sqrt G.det
  let k := s ^ (2 / p)
  have hs : 0 < s := mul_pos hσ (Real.sqrt_pos.2 hG.det_pos)
  have hk : 0 < k := Real.rpow_pos_of_pos hs _
  have hv : 0 ≤ lengthSq G v := hG.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hpow : k ^ ((p - 2) / 2) * k = s := by
    dsimp only [k]
    rw [← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    have h : 2 / p * ((p - 2) / 2) + 2 / p = 1 := by
      field_simp [(zero_lt_one.trans hp).ne']
      ring
    rw [h, Real.rpow_one]
  change (v ⬝ᵥ (k • G⁻¹) *ᵥ v) ^ ((p - 2) / 2) • ((k • G⁻¹) *ᵥ v) = _
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  change (k * lengthSq G v) ^ ((p - 2) / 2) • (k • (G⁻¹ *ᵥ v)) = _
  rw [Real.mul_rpow hk.le hv, smul_smul, mul_right_comm, hpow]
  unfold fluxVector
  rw [smul_smul, mul_assoc]

/-- The two-dimensional nondivergence coefficient obtained after
dividing the flux derivative by its positive radial factor. -/
def pChartPrincipal (p : ℝ) (A : Mat₂) (v : Covector) : Mat₂ :=
  A + ((p - 2) / (v ⬝ᵥ A *ᵥ v)) • vecMulVec (A *ᵥ v) (A *ᵥ v)

theorem pChartPrincipal_posDef {p : ℝ} (hp : 1 < p) {A : Mat₂}
    (hA : A.PosDef) {v : Covector} (hv : v ≠ 0) : (pChartPrincipal p A v).PosDef := by
  have hAinv : A⁻¹.PosDef := hA.inv
  have hInv : (A⁻¹)⁻¹ = A := A.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hq : 0 < v ⬝ᵥ A *ᵥ v := hA.dotProduct_mulVec_pos hv
  have hs : 0 < Real.sqrt A⁻¹.det * Real.sqrt (v ⬝ᵥ A *ᵥ v) ^ (p - 2) :=
    mul_pos (Real.sqrt_pos.2 hAinv.det_pos) (Real.rpow_pos_of_pos (Real.sqrt_pos.2 hq) _)
  have hC := conductivity_posDef hp hAinv hv
  change ((Real.sqrt A⁻¹.det * Real.sqrt (lengthSq A⁻¹ v) ^ (p - 2)) •
    ((A⁻¹)⁻¹ + ((p - 2) / lengthSq A⁻¹ v) • vecMulVec ((A⁻¹)⁻¹ *ᵥ v) ((A⁻¹)⁻¹ *ᵥ v))).PosDef at hC
  unfold lengthSq at hC
  rw [hInv] at hC
  have hd := hC.smul (inv_pos.mpr hs)
  change (((Real.sqrt A⁻¹.det * Real.sqrt (v ⬝ᵥ A *ᵥ v) ^ (p - 2))⁻¹) •
    ((Real.sqrt A⁻¹.det * Real.sqrt (v ⬝ᵥ A *ᵥ v) ^ (p - 2)) • pChartPrincipal p A v)).PosDef at hd
  rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at hd
  exact hd

end PLaplaceGenus

#print axioms PLaplaceGenus.pChartFlux_weightedPChartMatrix
#print axioms PLaplaceGenus.pChartPrincipal_posDef
