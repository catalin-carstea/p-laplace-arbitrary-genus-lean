import MetricSupport.Reconstruction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Matrix

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "D" => E →L[ℝ] ℝ

/-- The first derivative of the determinant of a two-dimensional metric. -/
def chartMetricDetDerivative (g : Mat₂) (d : Matrix (Fin 2) (Fin 2) D) : D :=
  (g 0 0 • d 1 1 + g 1 1 • d 0 0) - (g 0 1 • d 1 0 + g 1 0 • d 0 1)

/-- In dimension two the adjugate acts linearly on the first jet. -/
def chartMetricAdjugateDerivative (d : Matrix (Fin 2) (Fin 2) D) :
    Matrix (Fin 2) (Fin 2) D :=
  !![d 1 1, -d 0 1; -d 1 0, d 0 0]

def chartMetricInverseDerivative (g : Mat₂) (d : Matrix (Fin 2) (Fin 2) D)
    (i j : Fin 2) : D :=
  g.det⁻¹ • chartMetricAdjugateDerivative d i j +
    g.adjugate i j • (-(g.det ^ 2)⁻¹ • chartMetricDetDerivative g d)

def chartMetricVolumeDerivative (g : Mat₂) (d : Matrix (Fin 2) (Fin 2) D) : D :=
  (1 / (2 * Real.sqrt g.det)) • chartMetricDetDerivative g d

def chartMetricWeightedInverseDerivative (g : Mat₂) (d : Matrix (Fin 2) (Fin 2) D)
    (σ : ℝ) (dσ : D) (i j : Fin 2) : D :=
  (σ * Real.sqrt g.det) • chartMetricInverseDerivative g d i j +
    g⁻¹ i j • (σ • chartMetricVolumeDerivative g d + Real.sqrt g.det • dσ)

theorem hasFDerivAt_chartMetricDet
    {g : E → Mat₂} {d : Matrix (Fin 2) (Fin 2) D} {x : E}
    (hg : ∀ i j : Fin 2, HasFDerivAt (𝕜 := ℝ) (fun y : E => g y i j) (d i j) x) :
    HasFDerivAt (fun y => (g y).det) (chartMetricDetDerivative (g x) d) x := by
  simpa only [chartMetricDetDerivative, Matrix.det_fin_two] using
    (((hg 0 0).fun_mul (hg 1 1)).fun_sub ((hg 0 1).fun_mul (hg 1 0)))

theorem hasFDerivAt_chartMetricInverse
    {g : E → Mat₂} {d : Matrix (Fin 2) (Fin 2) D} {x : E}
    (hg : ∀ i j : Fin 2, HasFDerivAt (𝕜 := ℝ) (fun y : E => g y i j) (d i j) x)
    (hx : (g x).det ≠ 0) (i j : Fin 2) :
    HasFDerivAt (fun y => (g y)⁻¹ i j) (chartMetricInverseDerivative (g x) d i j) x := by
  have hAdj : HasFDerivAt (fun y => (g y).adjugate i j)
      (chartMetricAdjugateDerivative d i j) x := by
    simp only [chartMetricAdjugateDerivative, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact hg 1 1
    · exact (hg 0 1).neg
    · exact (hg 1 0).neg
    · exact hg 0 0
  have hInv := (hasDerivAt_inv hx).comp_hasFDerivAt x (hasFDerivAt_chartMetricDet hg)
  simpa only [chartMetricInverseDerivative, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.smul_apply, smul_eq_mul, Function.comp_apply] using hInv.fun_mul hAdj

/-- The first jet of the weighted inverse-metric density is determined by the
first jets of the metric and weight and the positive determinant. -/
theorem hasFDerivAt_chartMetricWeightedInverse
    {g : E → Mat₂} {d : Matrix (Fin 2) (Fin 2) D} {x : E}
    (hg : ∀ i j : Fin 2, HasFDerivAt (𝕜 := ℝ) (fun y : E => g y i j) (d i j) x)
    {σ : E → ℝ} {dσ : D} (hσ : HasFDerivAt σ dσ x)
    (hx : (g x).det ≠ 0) (i j : Fin 2) :
    HasFDerivAt (fun y => σ y * Real.sqrt (g y).det * (g y)⁻¹ i j)
      (chartMetricWeightedInverseDerivative (g x) d (σ x) dσ i j) x := by
  have hArea := (hasFDerivAt_chartMetricDet hg).sqrt hx
  simpa only [chartMetricWeightedInverseDerivative, chartMetricVolumeDerivative] using
    (hσ.fun_mul hArea).fun_mul (hasFDerivAt_chartMetricInverse hg hx i j)

#print axioms hasFDerivAt_chartMetricInverse
#print axioms hasFDerivAt_chartMetricWeightedInverse

end PLaplaceGenus
