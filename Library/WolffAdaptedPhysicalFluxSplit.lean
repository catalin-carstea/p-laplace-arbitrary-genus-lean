import WolffPhysicalMetricRemainder
import WolffCorrectedGradientNonvanishing
import WolffRoughFluxPiolaTest
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff BigOperators Matrix Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- In adapted coordinates the original coframe enters the relative
displacement by the transpose of the change-of-coordinate matrix. -/
def wolffCoframeTranspose (P : E → Mat₂) (ij : Fin 2 × Fin 2) (x : E) : ℝ :=
  (P x)ᵀ ij.1 ij.2

/-- The physical Piola coefficient contains the metric density and
conductivity factor in the adapted coordinates. -/
def wolffPiolaWeight (P : E → Mat₂) (γ : E → ℝ) (ij : Fin 2 × Fin 2) (x : E) : ℝ :=
  (γ x * (P x).det⁻¹) * P x ij.1 ij.2

/-- The full physical metric flux at one point, as a function of the
normalized original-coframe gradient. -/
def wolffMetricFluxAt (p h γ : ℝ) (P : Mat₂) (x v : E) : Covector :=
  γ • fluxVector p (P⁻¹ᵀ * P⁻¹) (P⁻¹ᵀ *ᵥ WithLp.ofLp ((h⁻¹ * Real.exp (x 0 / h)) • v))

/-- Recover the actual adapted-coordinate covector from the normalized
original-coframe gradient. -/
theorem wolff_adapted_covector_of_normalized
    {h : ℝ} (hh : 0 < h) {P : Mat₂} (hP : 0 < P.det)
    (x u v : E)
    (he : (h * Real.exp (-(x 0 / h))) • (Pᵀ *ᵥ WithLp.ofLp u) = WithLp.ofLp v) :
    P⁻¹ᵀ *ᵥ WithLp.ofLp ((h⁻¹ * Real.exp (x 0 / h)) • v) = WithLp.ofLp u := by
  have hs : (h⁻¹ * Real.exp (x 0 / h)) * (h * Real.exp (-(x 0 / h))) = 1 := by
    rw [Real.exp_neg]
    field_simp [hh.ne', Real.exp_ne_zero (x 0 / h)]
  rw [WithLp.ofLp_smul, ← he, smul_smul, hs, one_smul, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP.ne'),
    Matrix.transpose_one, Matrix.one_mulVec]

theorem wolff_adapted_metricFlux_split {p h : ℝ} (hp : 1 < p) (hh : 0 < h)
    {P : Mat₂} (hP : 0 < P.det) (γ : ℝ) (x a z g : E)
    (ha : DifferentiableAt ℝ (radialPFlux p) a)
    (he : (h * Real.exp (-(x 0 / h))) • (Pᵀ *ᵥ WithLp.ofLp g) = WithLp.ofLp (a + z)) :
    γ • fluxVector p (P⁻¹ᵀ * P⁻¹) (WithLp.ofLp g) =
      wolffMetricFluxAt p h γ P x a + fderiv ℝ (wolffMetricFluxAt p h γ P x) a z +
        (γ * P.det⁻¹) • (physicalWolffFluxWeight p h x •
          (P *ᵥ WithLp.ofLp (nonlinearRemainder (radialPFlux p) a z))) := by
  have hcov := wolff_adapted_covector_of_normalized hh hP x g (a + z) he
  have hrem := physicalMetricRemainder_eq_weighted_radial hp hh hP γ z x ha
  change nonlinearRemainder (wolffMetricFluxAt p h γ P x) a z = _ at hrem
  rw [← hrem, ← hcov]
  change wolffMetricFluxAt p h γ P x (a + z) = _
  unfold nonlinearRemainder
  abel

private theorem ofLp_chartAxis_scaled (v : Fin 2 → ℝ) :
    WithLp.ofLp (∑ i, v i • chartAxis i) = v := by
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, chartAxis, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single, PiLp.single]
  ext i
  simp [Pi.single_apply, Finset.sum_apply, mul_ite]

private theorem sum_adaptedFrame_axis (v : Fin 2 → ℝ) (x : E) (j : Fin 2) :
    (∑ m, adaptedCoordinateFrame (j,m) x * v m) = v j := by
  simp [adaptedCoordinateFrame, ite_mul]

/-- Identify the actual coframe displacement from the continuous
closed-patch jet and its canonical Sobolev readings. -/
theorem wolff_coframe_relativeDisplacement_ae
    {Ω : Opens E} {h : ℝ} {r : ChartH Ω 4} (J : PhysicalClosedH4Jet Ω h r) (P : E → Mat₂) :
    ∀ᵐ x ∂(volume : Measure E).restrict Ω, ∀ hx : x ∈ Ω,
      WithLp.ofLp (physicalRelativeDisplacement h adaptedCoordinateFrame (wolffCoframeTranspose P) r x) =
        (P x)ᵀ *ᵥ WithLp.ofLp (J.scaledDisplacement ⟨x, subset_closure hx⟩) := by
  filter_upwards [J.scaledDisplacement_ae] with x hJ hx
  rw [hJ hx]
  unfold physicalRelativeDisplacement
  rw [ofLp_chartAxis_scaled]
  funext i
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [sum_adaptedFrame_axis]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    chartAxis, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single, Pi.single_apply]
  fin_cases j <;> simp

set_option linter.unusedSimpArgs false in
theorem wolff_relativeDisplacement_zero_ae {Ω : Opens E} (h : ℝ) (P : E → Mat₂) :
    physicalRelativeDisplacement h adaptedCoordinateFrame (wolffCoframeTranspose P) (0 : ChartH Ω 4)
      =ᵐ[(volume : Measure E).restrict Ω] 0 := by
  have hval (k : ℕ) : Wkp.value k (0 : ChartH Ω k) = 0 := by
    rw [← Wkp.valueL_apply, map_zero]
  have hfirst : Wkp.firstOrder 3 (0 : ChartH Ω 4) = 0 := by
    rw [← Wkp.firstOrderL_apply, map_zero]
  have hgrad : W1p.gradient (Wkp.firstOrder 3 (0 : ChartH Ω 4)) = 0 := by
    rw [hfirst, ← W1p.gradientL_apply, map_zero]
  have hgradAe : (W1p.gradient (Wkp.firstOrder 3 (0 : ChartH Ω 4)) : E → E)
      =ᵐ[(volume : Measure E).restrict Ω] 0 := by
    rw [hgrad]
    exact Lp.coeFn_zero _ _ _
  have hu : (Wkp.value 4 (0 : ChartH Ω 4) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] 0 := by
    rw [hval 4]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [hu, hgradAe] with x hx hd
  -- simp now rewrites `Wkp.value 4 0` to `0` before using `hx`; rewrite with `hx`, `hd` first.
  simp only [physicalRelativeDisplacement, chartDirectionalRead, hx, hd]
  simp

/-- The physical weak remainder flux is the vector in the pointwise
metric expansion, with the same normalization and Piola density. -/
theorem adaptedRadialRemainderFlux_piola_ae
    {Ω : Opens E} (p h : ℝ) (γ : E → ℝ) (a : E → E) (P : E → Mat₂) (r : ChartH Ω 4) :
    ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      WithLp.ofLp (adaptedRadialRemainderFlux h p a (wolffCoframeTranspose P)
        (wolffPiolaWeight P γ) r 0 x) =
      (γ x * (P x).det⁻¹) • ((P x) *ᵥ WithLp.ofLp (nonlinearRemainder (radialPFlux p) (a x)
        (physicalRelativeDisplacement h adaptedCoordinateFrame (wolffCoframeTranspose P) r x))) := by
  filter_upwards [wolff_relativeDisplacement_zero_ae (Ω := Ω) h P] with x hx
  funext i
  simp only [adaptedRadialRemainderFlux, WithLp.ofLp_toLp, physicalWeightedFluxDifference, hx,
    Pi.zero_apply, nonlinearRemainder, add_zero, sub_self, map_zero, sub_zero]
  simp only [wolffPiolaWeight, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms wolff_adapted_metricFlux_split
#print axioms wolff_coframe_relativeDisplacement_ae
#print axioms adaptedRadialRemainderFlux_piola_ae
end PLaplaceGenus.Wolff
