import ConductivityFactorInverse
import ConductivityCritical
import FieldMap
import LpExponentInclusion
import Mathlib.MeasureTheory.Function.L2Space

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean operator of the conductivity factor. -/
noncomputable def conductivityFactorCLM (p : ℝ) (G : Mat₂) (a : Covector) :
    Plane →L[ℝ] Plane :=
  (Matrix.toEuclideanLin (conductivityFactor p G a)).toContinuousLinearMap

/-- In the superquadratic range the factored conductivity is continuous
through a zero background, in operator norm. -/
theorem continuous_conductivityFactorCLM {p : ℝ} (hp : 2 < p)
    {G : Mat₂} (hG : G.PosDef) : Continuous (conductivityFactorCLM p G) := by
  have hc : Continuous (conductivity p G) :=
    continuousOn_univ.mp (continuousOn_conductivity_superquadratic hp
      continuous_const.continuousOn continuous_id.continuousOn (fun _ _ => hG))
  exact continuousOn_univ.mp
    (cholesky₂_clm_continuousOn.comp hc.continuousOn
      (fun a _ => conductivity_posDef_or_zero hp hG a))

/-- The weighted energy of one covector is its conductivity pairing. -/
theorem norm_conductivityFactorCLM_sq {p : ℝ} (hp : 2 < p) {G : Mat₂} (hG : G.PosDef)
    (a : Covector) (w : Plane) :
    ‖conductivityFactorCLM p G a w‖ ^ 2 =
      (WithLp.ofLp w) ⬝ᵥ conductivity p G a *ᵥ (WithLp.ofLp w) :=
  norm_cholesky₂_clm_sq (conductivity_posDef_or_zero hp hG a) w

theorem conductivityFactorCLM_zero {p : ℝ} (hp : 2 < p) (G : Mat₂) :
    conductivityFactorCLM p G 0 = 0 := by
  unfold conductivityFactorCLM conductivityFactor
  rw [conductivity_zero_of_superquadratic hp]
  apply ContinuousLinearMap.ext
  intro a
  apply WithLp.ofLp_injective 2
  change cholesky₂ (0 : Mat₂) *ᵥ WithLp.ofLp a = 0
  have hz : cholesky₂ (0 : Mat₂) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [cholesky₂]
  rw [hz, zero_mulVec]

/-- An essentially bounded superquadratic background defines a bounded
weighted-gradient map from Lp to L² on a finite measure chart. -/
theorem exists_weightedLpConductivity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpTop : p ≠ ⊤)
    {g : Mat₂} (hg : g.PosDef) (a : Lp Plane p μ) {R : ℝ} (hR : ∀ᵐ x ∂μ, ‖a x‖ ≤ R) :
    ∃ D : Lp Plane p μ →L[ℝ] Lp Plane 2 μ,
      (∀ b, D b =ᵐ[μ] fun x => conductivityFactorCLM p.toReal g (WithLp.ofLp (a x)) (b x)) ∧
      (∀ b, ‖D b‖ ^ 2 = ∫ x, (WithLp.ofLp (b x)) ⬝ᵥ
        conductivity p.toReal g (WithLp.ofLp (a x)) *ᵥ (WithLp.ofLp (b x)) ∂μ) := by
  have hpr : 2 < p.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hpTop hp
  let L (v : Plane) := conductivityFactorCLM p.toReal g (WithLp.ofLp v)
  have hL : Continuous L := (continuous_conductivityFactorCLM hpr hg).comp (PiLp.continuous_ofLp 2 _)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) R).bddAbove_image hL.norm.continuousOn
  let F (x : X) := L (a x)
  have hF : AEStronglyMeasurable F μ := hL.comp_aestronglyMeasurable (Lp.aestronglyMeasurable a)
  have hbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ C.toNNReal := by
    filter_upwards [hR] with x hx
    have hxBall : a x ∈ Metric.closedBall (0 : Plane) R := by simpa [Metric.mem_closedBall] using hx
    exact (hC ⟨a x, hxBall, rfl⟩).trans (Real.le_coe_toNNReal _)
  let I : Lp Plane p μ →L[ℝ] Lp Plane 2 μ := LpExponent.inclusion hp.le
  let D : Lp Plane p μ →L[ℝ] Lp Plane 2 μ := (lpFieldMap F hF C.toNNReal hbound).comp I
  have hD (b : Lp Plane p μ) : D b =ᵐ[μ] fun x => F x (b x) := by
    filter_upwards [lpFieldMap_ae F hF C.toNNReal hbound (I b), LpExponent.inclusion_coe hp.le b]
      with x hx hi
    change (lpFieldMap F hF C.toNNReal hbound (I b)) x = F x (b x)
    rw [hx, hi]
  refine ⟨D, hD, fun b => ?_⟩
  have hnorm := norm_Lp_rpow_eq_integral (D b)
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  refine hnorm.trans (integral_congr_ae ?_)
  filter_upwards [hD b] with x hx
  rw [hx]
  exact norm_conductivityFactorCLM_sq hpr hg _ _

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weightedLpConductivity
