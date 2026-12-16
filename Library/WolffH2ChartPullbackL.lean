import WolffH2ChartPullback
import WolffUniformSobolevLift

noncomputable section

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The order-two chart pullback is a fixed continuous-linear map.
Its lower-order value already comes from the standard W¹,²
change-of-variables map, and uniqueness retains the H² bounds. -/
theorem exists_H2_chart_pullbackL {U V : Opens E}
    (Φ : E → E) (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : InjOn Φ U) (hmaps : MapsTo Φ U V)
    {D c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hD : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ D)
    (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)
    (hcoef : ∀ i j : Fin 2, ∀ x ∈ U, let a (y : E) := (fderiv ℝ Φ y (e j)) i
      |a x| ≤ M ∧ ‖∇ a x‖ ≤ M) :
    ∃ (C : ℝ) (P : AffineSobolevSpace V 2 →L[ℝ] AffineSobolevSpace U 2), 0 ≤ C ∧
      (∀ u, (Wkp.value 2 (P u) : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
        (Wkp.value 2 u : E → ℝ) ∘ Φ) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ u,
        semiclassicalWkpNormSq h 2 (P u) ≤ C * semiclassicalWkpNormSq h 2 u := by
  let μ : Measure E := volume
  have hΦd : DifferentiableOn ℝ Φ (U : Set E) := (hΦ.differentiable (by simp)).differentiableOn
  let P₀ : W1p μ V 2 →L[ℝ] W1p μ U 2 :=
    W1p.compL Φ (by norm_num) hΦd hinj hmaps hD hc hdet
  let T : AffineSobolevSpace V 2 →L[ℝ] Lp ℝ 2 (μ.restrict U) :=
    (Wkp.valueL 1).comp (P₀.comp (Wkp.lowerOrderL 1))
  have hT (u : AffineSobolevSpace V 2) :
      (T u : E → ℝ) =ᵐ[μ.restrict U] (Wkp.value 2 u : E → ℝ) ∘ Φ := by
    change (Wkp.value 1 (P₀ (Wkp.lowerOrder 1 u)) : E → ℝ) =ᵐ[μ.restrict U]
      (Wkp.value 2 u : E → ℝ) ∘ Φ
    rw [Wkp.value_one, Wkp.value_succ, Wkp.value_one]
    exact W1p.value_compL_ae Φ (by norm_num) hΦd hinj hmaps hD hc hdet (Wkp.lowerOrder 1 u)
  have hLocal := exists_H2_chart_pullback Φ hΦ hinj hmaps hc hM hD hdet hcoef
  refine Exists.elim hLocal (fun C hC => ?_)
  let S (h : ℝ) (u : AffineSobolevSpace V 2) := C * semiclassicalWkpNormSq h 2 u
  have hOne (u : AffineSobolevSpace V 2) : S 1 u ≤ (Real.sqrt C * ‖u‖) ^ 2 := by
    change C * semiclassicalWkpNormSq 1 2 u ≤ _
    rw [semiclassicalWkpNormSq_one, mul_pow, Real.sq_sqrt hC.1]
  have hLoc (h : ℝ) (hh : 0 ≤ h) (h₁ : h ≤ 1) (u : AffineSobolevSpace V 2) :
      ∃ v : AffineSobolevSpace U 2, Wkp.value 2 v = T u ∧ semiclassicalWkpNormSq h 2 v ≤ S h u := by
    obtain ⟨v, hv, hvN⟩ := hC.2 h hh h₁ u
    exact ⟨v, Lp.ext (hv.trans (hT u).symm), hvN⟩
  have hLift := exists_uniform_wkp_lift_of_estimates U 2 T S (Real.sqrt_nonneg C) hOne hLoc
  refine Exists.elim hLift (fun P hP => ?_)
  refine ⟨C, P, hC.1, fun u => ?_, hP.2⟩
  rw [hP.1 u]
  exact hT u

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_H2_chart_pullbackL
