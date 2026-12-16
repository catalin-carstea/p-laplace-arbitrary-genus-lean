import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The coordinate density and metric in an oriented chart of a surface. -/

noncomputable section

namespace PLaplaceGenus

open Matrix

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ
abbrev Covector := Fin 2 → ℝ

def lengthSq (G : Mat₂) (v : Covector) : ℝ := v ⬝ᵥ G⁻¹ *ᵥ v

/-- Matrix of the unweighted linearized flux density at a covector. -/
def conductivity (p : ℝ) (G : Mat₂) (v : Covector) : Mat₂ :=
  let q := lengthSq G v
  let w := G⁻¹ *ᵥ v
  (Real.sqrt G.det * Real.sqrt q ^ (p - 2)) •
    (G⁻¹ + ((p - 2) / q) • vecMulVec w w)

/-- Squared covector length read from the density determinant. -/
def measuredLengthSq (p : ℝ) (C : Mat₂) : ℝ :=
  (C.det / (p - 1)) ^ (1 / (p - 2))

def reconstruct (p : ℝ) (C : Mat₂) (v : Covector) : Mat₂ :=
  ((p - 1) * measuredLengthSq p C)⁻¹ •
    ((v ⬝ᵥ C *ᵥ v) • C⁻¹ + (p - 2) • vecMulVec v v)

private theorem det_one_add_outer (a : ℝ) (w v : Covector) :
    (1 + a • vecMulVec w v).det = 1 + a * (v ⬝ᵥ w) := by
  rw [← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, smul_eq_mul]

/-- The determinant and recovery identities of Lemma 5.1 for an arbitrary metric matrix. -/
theorem pointwise_reconstruction {p : ℝ} (hp : 1 < p) (hp₂ : p ≠ 2)
    {G : Mat₂} (hG : G.PosDef) {v : Covector} (hv : v ≠ 0) :
    (conductivity p G v).det = (p - 1) * Real.sqrt (lengthSq G v) ^ (2 * p - 4) ∧
    measuredLengthSq p (conductivity p G v) = lengthSq G v ∧
    reconstruct p (conductivity p G v) v = G := by
  let q := lengthSq G v
  let w := G⁻¹ *ᵥ v
  let s := Real.sqrt q
  let t := Real.sqrt G.det * s ^ (p - 2)
  let a := (p - 2) / q
  let C := conductivity p G v
  have hq : 0 < q := by simpa [q, lengthSq] using hG.inv.dotProduct_mulVec_pos hv
  have hs : 0 < s := Real.sqrt_pos.2 hq
  have hsq : s ^ 2 = q := Real.sq_sqrt hq.le
  have hunit := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hsym : Gᵀ = G := by simpa using hG.isHermitian.eq
  have hw : w ᵥ* G = v := by
    rw [← mulVec_transpose, hsym, show w = G⁻¹ *ᵥ v from rfl,
      mulVec_mulVec, G.mul_nonsing_inv hunit, one_mulVec]
  have haq : a * q = p - 2 := div_mul_cancel₀ _ hq.ne'
  have hCG : C * G = t • (1 + a • vecMulVec w v) := by
    change (t • (G⁻¹ + a • vecMulVec w w)) * G = _
    rw [Matrix.smul_mul, add_mul, G.nonsing_inv_mul hunit, Matrix.smul_mul, vecMulVec_mul, hw]
  have hCv : C *ᵥ v = (t * (p - 1)) • w := by
    change (t • (G⁻¹ + a • vecMulVec w w)) *ᵥ v = _
    rw [smul_mulVec, add_mulVec, smul_mulVec, vecMulVec_mulVec,
      dotProduct_comm w v, op_smul_eq_smul]
    change t • (w + a • (q • w)) = _
    rw [smul_smul a, haq]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hpower : (s ^ (p - 2)) ^ (2 : ℕ) = s ^ (2 * p - 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
    ring_nf
  have hdet : C.det = (p - 1) * s ^ (2 * p - 4) := by
    have hd := congrArg Matrix.det hCG
    rw [det_mul, det_smul, det_one_add_outer] at hd
    change C.det * G.det = t ^ 2 * (1 + a * q) at hd
    dsimp only [t] at hd
    rw [haq, mul_pow, Real.sq_sqrt hG.det_pos.le, hpower] at hd
    apply mul_right_cancel₀ hG.det_pos.ne'
    calc C.det * G.det = _ := hd
         _ = _ := by ring
  have hlen : measuredLengthSq p C = q := by
    rw [measuredLengthSq, hdet, mul_div_cancel_left₀ _ (by linarith : p - 1 ≠ 0),
      ← Real.rpow_mul hs.le, show (2 * p - 4) * (1 / (p - 2)) = 2 by
        field_simp [sub_ne_zero.mpr hp₂]; ring]
    simpa using hsq
  refine ⟨hdet, hlen, ?_⟩
  have hCunit : IsUnit C.det := isUnit_iff_ne_zero.mpr (by
    rw [hdet]; exact mul_ne_zero (by linarith) (Real.rpow_pos_of_pos hs _).ne')
  have hcontract : v ⬝ᵥ C *ᵥ v = t * (p - 1) * q := by rw [hCv, dotProduct_smul]; rfl
  have houter : C * vecMulVec v v = (t * (p - 1)) • vecMulVec w v := by
    rw [mul_vecMulVec, hCv, smul_vecMulVec]
  have hscale : (p - 1) * q ≠ 0 := mul_ne_zero (by linarith) hq.ne'
  have hnum : (v ⬝ᵥ C *ᵥ v) • C⁻¹ + (p - 2) • vecMulVec v v = ((p - 1) * q) • G := by
    apply_fun (C * ·) using fun X Y h => by
      simpa only [← Matrix.mul_assoc, C.nonsing_inv_mul hCunit, one_mul] using
        congrArg (C⁻¹ * ·) h
    dsimp only
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, C.mul_nonsing_inv hCunit,
      houter, hcontract, Matrix.mul_smul, hCG, smul_add, smul_add]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    linear_combination -(p - 1) * t * (vecMulVec w v i j) * haq
  change ((p - 1) * measuredLengthSq p C)⁻¹ • _ = G
  rw [hlen, hnum, smul_smul, inv_mul_cancel₀ hscale, one_smul]

/-- Under a positive-Jacobian change of coordinates, the reconstructed metric
transforms as a covariant two-tensor. -/
theorem reconstruct_change_coordinates (p : ℝ) (P C : Mat₂) (v : Covector)
    (hP : 0 < P.det) (hC : 0 < C.det) :
    reconstruct p (P.det⁻¹ • (P * C * Pᵀ)) (P⁻¹ᵀ *ᵥ v) =
      P⁻¹ᵀ * reconstruct p C v * P⁻¹ := by
  let D := P * C * Pᵀ
  let u := P⁻¹ᵀ *ᵥ v
  have hunit := isUnit_iff_ne_zero.mpr hP.ne'
  have htranspose : Pᵀ * P⁻¹ᵀ = 1 := by
    rw [← transpose_mul, P.nonsing_inv_mul hunit, transpose_one]
  have hDu : D *ᵥ u = P *ᵥ C *ᵥ v := by
    dsimp only [D, u]
    rw [← mulVec_mulVec, mulVec_mulVec v, htranspose, one_mulVec, ← mulVec_mulVec]
  have hpair : u ⬝ᵥ (P.det⁻¹ • D) *ᵥ u = P.det⁻¹ * (v ⬝ᵥ C *ᵥ v) := by
    rw [smul_mulVec, dotProduct_smul, hDu, dotProduct_mulVec u P]
    have hu : u ᵥ* P = v := by
      rw [← mulVec_transpose]
      change Pᵀ *ᵥ P⁻¹ᵀ *ᵥ v = v
      rw [mulVec_mulVec, htranspose, one_mulVec]
    rw [hu, smul_eq_mul]
  have hDdet : D.det = P.det * C.det * P.det := by simp [D, det_mul]
  have hdet : (P.det⁻¹ • D).det = C.det := by
    rw [det_smul, hDdet]
    change P.det⁻¹ ^ 2 * _ = _
    field_simp
  let := invertibleOfNonzero (inv_ne_zero hP.ne')
  have hinv : (P.det⁻¹ • D)⁻¹ = P.det • (P⁻¹ᵀ * C⁻¹ * P⁻¹) := by
    have hDu' : IsUnit D.det := isUnit_iff_ne_zero.mpr (by rw [hDdet]; positivity)
    rw [D.inv_smul _ hDu', invOf_eq_inv, inv_inv]
    simp only [D, Matrix.mul_inv_rev, transpose_nonsing_inv, Matrix.mul_assoc]
  have houter : P⁻¹ᵀ * vecMulVec v v * P⁻¹ = vecMulVec u u := by
    rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]
  change reconstruct p (P.det⁻¹ • D) u = _
  unfold reconstruct measuredLengthSq
  rw [hdet, hpair, hinv, smul_smul, Matrix.mul_smul, Matrix.smul_mul, mul_add,
    add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, houter]
  congr 3
  field_simp

end PLaplaceGenus
