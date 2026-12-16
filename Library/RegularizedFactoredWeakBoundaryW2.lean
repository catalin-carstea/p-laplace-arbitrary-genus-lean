import PlanarWeakBoundaryW2
import RegularizedFactoredFluxMemLp

open Filter Set Function MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal NNReal Topology InnerProductSpace Gradient Distributions ContDiff

noncomputable section

namespace PLaplaceGenus

private abbrev E := ChartPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
/-- Local boundary H² for the actual positively regularized factored p-current. -/
theorem exists_Wkp_two_of_regularized_factored_pFlux_smooth_lift
    {U W V D : Opens E} (hUD : U ≤ D) (hDH : D ≤ chartNormalHalfSpace)
    (hWU : W ≤ U) (hVD : V ≤ D)
    [IsFiniteMeasure ((Vol).restrict (W : Set E))]
    (hshift : ∀ t : ℝ, MapsTo (· + t • e 1) chartNormalHalfSpace chartNormalHalfSpace)
    (hback : ∀ (t : ℝ) x, x + t • e 1 ∈ chartNormalHalfSpace → x ∈ chartNormalHalfSpace)
    (u lift : W1p Vol chartNormalHalfSpace 2)
    (hz : u - lift ∈ w1p0Submodule Vol chartNormalHalfSpace 2)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hfval : (W1p.value lift : E → ℝ) =ᵐ[(Vol).restrict (chartNormalHalfSpace : Set E)] f)
    {s ε δ M Λ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hs₀ : -(1 / 2 : ℝ) ≤ s) (hs₁ : s ≤ 0)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    {A : E → E →L[ℝ] E} (hA : Continuous A) (hMA : ∀ x, ‖A x‖ ≤ M)
    (hAvar : ∀ x y, ‖A y - A x‖ ≤ Λ * ‖y - x‖)
    (hweak : ∀ {P : Opens E}, P ≤ D → ∀ φ : 𝓓(P, ℝ),
      ∫ x in (P : Set E), fderiv ℝ (φ : E → ℝ) x
        (regularizedFactoredFlux s ε δ (A x) (W1p.gradient u x)) = 0)
    {η ξ : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηU : ∀ x ∈ U, η x = 1)
    {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ x, ‖∇ η x‖ ≤ B)
    (hηV : tsupport η ∩ (chartNormalHalfSpace : Set E) ⊆ V)
    (htV : ∀ᶠ t in 𝓝[>] (0 : ℝ), MapsTo (· + t • e 1) V D)
    (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ)
    (hξU : tsupport ξ ∩ (chartNormalHalfSpace : Set E) ⊆ U)
    (hξW : EqOn ξ 1 W) :
    ∃ w : Wkp Vol W 2 2, Wkp.firstOrder 1 w = W1p.restrictL (hWU.trans (hUD.trans hDH)) u := by
  let C := (1 + 2 * |s|) * ε ^ s
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hFMono := fun x => regularizedFactoredFlux_strong_monotone (δ := δ) hε hs₀ hs₁ (A x)
  have hFLip := fun x => regularizedFactoredFlux_norm_sub_le hε hs₁ hδ.le hM (A x) (hMA x)
  have hFVar x y a :
      ‖regularizedFactoredFlux s ε δ (A y) a - regularizedFactoredFlux s ε δ (A x) a‖ ≤
        (2 * M * C * Λ) * ‖y - x‖ * ‖a‖ := by
    have h := regularizedFactoredFlux_factor_sub_le (δ := δ) hε hs₁ hM
      (A x) (A y) (hMA x) (hMA y) a
    calc
      _ ≤ (2 * M * C) * ‖A y - A x‖ * ‖a‖ := h
      _ ≤ (2 * M * C) * (Λ * ‖y - x‖) * ‖a‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hAvar x y) (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  have hJ := memLp_regularizedFactoredFlux hε hs₁ hδ.le hM hA.aestronglyMeasurable hMA
    (Lp.memLp (W1p.gradient u))
  exact exists_Wkp_two_of_planar_weak_flux_smooth_lift (F := fun x => regularizedFactoredFlux s ε δ (A x)) hUD hDH hWU hVD
    hshift hback u lift hz hf hfc hfval hδ (by positivity) (by positivity)
    hFMono hFLip hFVar hJ hweak hη hηc hη01 hηU hB hgB hηV htV hξ hξc hξU hξW

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_Wkp_two_of_regularized_factored_pFlux_smooth_lift
