import Proof.WolffProfile
import MetricSupport.Reconstruction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped Matrix

namespace PLaplaceGenus.Wolff

/-- The leading flux derivative at the unit vector with angle φ. -/
noncomputable def adaptedPrincipal (p φ : ℝ) : Mat₂ :=
  !![1 + (p - 2) * Real.cos φ ^ 2, (p - 2) * Real.cos φ * Real.sin φ;
     (p - 2) * Real.cos φ * Real.sin φ, denom p φ]

/-- Jacobian of the unmodulated change of coordinates. -/
noncomputable def adaptedLeadingJacobian (p φ : ℝ) : Mat₂ :=
  !![1, -((p - 2) * Real.cos φ * Real.sin φ) / denom p φ;
     0, Real.sqrt (p - 1) / denom p φ]

theorem det_adaptedPrincipal (p φ : ℝ) : (adaptedPrincipal p φ).det = p - 1 := by
  rw [det_fin_two]
  simp only [adaptedPrincipal, denom, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination ((p - 2) * Real.cos φ ^ 2 + (p - 1)) * Real.sin_sq_add_cos_sq φ

theorem det_adaptedLeadingJacobian (p φ : ℝ) :
    (adaptedLeadingJacobian p φ).det = Real.sqrt (p - 1) / denom p φ := by
  simp [det_fin_two, adaptedLeadingJacobian]

theorem adaptedLeadingJacobian_det_lower {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    0 < Real.sqrt (p - 1) / max 1 (p - 1) ∧
      Real.sqrt (p - 1) / max 1 (p - 1) ≤ (adaptedLeadingJacobian p φ).det := by
  have hk : 0 < Real.sqrt (p - 1) := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  refine ⟨div_pos hk (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), ?_⟩
  rw [det_adaptedLeadingJacobian]
  exact div_le_div_of_nonneg_left hk.le (denom_pos hp φ) (denom_bounds hp φ).2.2

/-- The leading congruence reduces the oscillatory principal matrix to the
identity with the marked Jacobian factor. -/
theorem adaptedLeadingJacobian_congr {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    let P := adaptedLeadingJacobian p φ
    P * adaptedPrincipal p φ * Pᵀ = (Real.sqrt (p - 1) * P.det) • (1 : Mat₂) := by
  dsimp only
  rw [det_adaptedLeadingJacobian]
  have hd := (denom_pos hp φ).ne'
  have hκ : Real.sqrt (p - 1) ^ 2 = p - 1 := Real.sq_sqrt (sub_nonneg.mpr hp.le)
  have hdet := det_adaptedPrincipal p φ
  rw [det_fin_two] at hdet
  simp only [adaptedPrincipal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two] <;>
    simp [adaptedPrincipal, adaptedLeadingJacobian] <;>
    field_simp [hd]
  · linear_combination hdet - hκ
  · simp
  · ring
  · simp

/-- The unmodulated pair of adapted real coordinates for the Wolff profile. -/
noncomputable def adaptedCoordinates {p : ℝ} (hp : 1 < p) (h : ℝ) (z : Covector) : Covector :=
  ![z 0 + h * Real.log (amplitude hp (z 1 / h)), -h / Real.sqrt (p - 1) * phase hp (z 1 / h)]

theorem hasFDerivAt_adaptedCoordinates {p h : ℝ} (hp : 1 < p) (hh : h ≠ 0) (z : Covector) :
    HasFDerivAt (adaptedCoordinates hp h)
      (adaptedLeadingJacobian p (phase hp (z 1 / h))).mulVecLin.toContinuousLinearMap z := by
  let s := z 1 / h
  let φ := phase hp s
  let r := amplitude hp s
  let d := denom p φ
  let κ := Real.sqrt (p - 1)
  let a := -((p - 2) * Real.cos φ * Real.sin φ) / d
  let b := κ / d
  have hd : d ≠ 0 := (denom_pos hp φ).ne'
  have hκpos : 0 < κ := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have hκ : κ ^ 2 = p - 1 := Real.sq_sqrt (sub_nonneg.mpr hp.le)
  have hr : r ≠ 0 := (amplitude_pos hp s).ne'
  have hslow : HasDerivAt (fun y : ℝ => y / h) (1 / h) (z 1) := (hasDerivAt_id _).div_const h
  have hlog : HasDerivAt (fun y : ℝ => h * Real.log (amplitude hp (y / h))) a (z 1) := by
    have H := (((amplitude_hasDerivAt hp s).log hr).comp (z 1) hslow).const_mul h
    have hv : h * ((-(p - 2) * Real.cos φ * Real.sin φ * r / d / r) * (1 / h)) = a := by
      dsimp only [a]
      field_simp [hr, hd, hh]
    exact hv ▸ H
  have hphase : HasDerivAt (fun y : ℝ => -h / κ * phase hp (y / h)) b (z 1) := by
    have H := ((phase_hasDerivAt hp s).comp (z 1) hslow).const_mul (-h / κ)
    have hv : -h / κ * ((-(p - 1) / d) * (1 / h)) = b := by
      dsimp only [b]
      field_simp [hd, hh, hκpos.ne']
      linear_combination -hκ
    exact hv ▸ H
  let π (i : Fin 2) : Covector →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L : Covector →L[ℝ] Covector := ContinuousLinearMap.pi ![π 0 + a • π 1, b • π 1]
  have hdlog := hlog.comp_hasFDerivAt (f := (π 1 : Covector → ℝ)) z (π 1).hasFDerivAt
  have hdphase := hphase.comp_hasFDerivAt (f := (π 1 : Covector → ℝ)) z (π 1).hasFDerivAt
  have hL : HasFDerivAt (adaptedCoordinates hp h) L z := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (π 0).hasFDerivAt.add hdlog
    · exact hdphase
  have hEq : L = (adaptedLeadingJacobian p φ).mulVecLin.toContinuousLinearMap := by
    ext w i
    fin_cases i <;>
      simp [L, π, adaptedLeadingJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, κ, d]
  exact hEq ▸ hL

/-- The derivative of the composition with the slow coordinate modulation
is exactly the product of the two chart Jacobians. -/
theorem hasFDerivAt_adaptedCoordinates_comp {p h : ℝ} (hp : 1 < p) (hh : h ≠ 0)
    {F : Covector → Covector} {D : Covector →L[ℝ] Covector} {z : Covector}
    (hF : HasFDerivAt F D z) :
    HasFDerivAt (adaptedCoordinates hp h ∘ F)
      ((adaptedLeadingJacobian p (phase hp (F z 1 / h))).mulVecLin.toContinuousLinearMap.comp D) z :=
  (hasFDerivAt_adaptedCoordinates hp hh (F z)).comp z hF

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.adaptedLeadingJacobian_det_lower
#print axioms PLaplaceGenus.Wolff.adaptedLeadingJacobian_congr
#print axioms PLaplaceGenus.Wolff.hasFDerivAt_adaptedCoordinates_comp
