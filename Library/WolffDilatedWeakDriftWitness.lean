import WolffDilatedDistributionH1
import WolffDistributionDriftEquation
import WolffAffineWkpNorm

noncomputable section

set_option maxHeartbeats 8600000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal NNReal ContDiff Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A rescaled L² distributional solution with H² forcing produces the
bounded H¹ witness and the exact signed weak drift equation needed by
the higher derivative iteration. -/
theorem exists_W1p_weakDrift_of_dilatedDistribution_uniform
    {Ω V U : Opens E} {x₀ : E} {r R : ℝ}
    (hV : (V : Set E) = ball x₀ R) (hU : (U : Set E) = ball x₀ r)
    (hrR : r < R) (hVΩ : closure (V : Set E) ⊆ (Ω : Set E))
    {lo hi : ℝ} (hlo : 0 < lo)
    (K B : Fin 2 → Fin 2 → ℝ≥0)
    (Czero Cdrift : ℝ) (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift)
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ) {Aₜ : E → G →L[ℝ] E} (_hA : ContDiff ℝ ∞ Aₜ)
      (_hell : UniformlyEllipticOn (V : Set E) (fun x i j => transposeTestCoefficient Aₜ i j x) lo hi)
      (_hK : ∀ i j, LipschitzWith (K i j) (transposeTestCoefficient Aₜ i j))
      (_hB : ∀ i j x, ‖fderiv ℝ (transposeTestCoefficient Aₜ i j) x (e j)‖ ≤ (B i j : ℝ)),
      let a (x : E) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => transposeTestCoefficient Aₜ i j x
      ∀ {b : E → E} {c : E → ℝ},
      ContDiff ℝ ∞ b → ContDiff ℝ ∞ c →
      (∀ x ∈ (Ω : Set E), |coordinateDivergence b x - c x| ≤ Czero) →
      (∀ i : Fin 2, ∀ x ∈ (Ω : Set E), |b x i| ≤ Cdrift) →
      MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ ((volume : Measure E).restrict U) →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ j x, x ∈ U → |b x j| ≤ M ∧ ‖∇ (fun y => b y j) x‖ ≤ M ∧
        ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ (fun z => b z j) y (e i)) x‖ ≤ M) →
      (∀ x ∈ U, |c x| ≤ M ∧ ‖∇ c x‖ ≤ M ∧
        ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ c y (e i)) x‖ ≤ M) →
      ∀ (W : AffineSobolevSpace Ω 0) (Fhat : AffineSobolevSpace Ω 2),
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ω →
        (∫ x in Ω, Wkp.value 0 W x * divergenceTestExpression Aₜ b c φ x) =
          ∫ x in Ω, (h ^ 2 * Wkp.value 2 Fhat x) * φ x) →
      ∃ (hUΩ : U ≤ Ω) (u : AffineSobolevSpace U 1),
        (W1p.value u : E → ℝ) =ᵐ[(volume : Measure E).restrict U] Wkp.value 0 W ∧
        ‖W1p.gradient u‖ ≤ C * (‖W‖ + h ^ 2 * ‖Fhat‖) ∧
        HasWeakDriftEquation a b c u (Wkp.value 2 ((-(h ^ 2)) • Wkp.restrictL hUΩ 2 Fhat)) := by
  have hUΩ : U ≤ Ω := by
    have hUV : U ≤ V := by
      change (U : Set E) ⊆ (V : Set E)
      rw [hU, hV]
      exact ball_subset_ball hrR.le
    exact hUV.trans (subset_closure.trans hVΩ)
  obtain ⟨C, hC, hGrad⟩ :=
    exists_W1p_of_dilatedDivergenceEquation_uniform hV hU hrR hVΩ (hi := hi) hlo K B
      Czero Cdrift hZero hDrift
  let D := 1 + Czero + 2 * Cdrift
  have hD : 1 ≤ D := by dsimp [D]; linarith
  refine ⟨C * D, by positivity, ?_⟩
  intro h Aₜ hA hell hK hB a b c hb hc hD₀ hD₁ hcoeff M hM hB₁ hC₁ W Fhat hEq
  let H (x : E) := h ^ 2 * Wkp.value 2 Fhat x
  let Hᵤ := h ^ 2 • Wkp.value 2 (Wkp.restrictL hUΩ 2 Fhat)
  have hH' : MemLp H 2 ((volume : Measure E).restrict Ω) :=
    (Lp.memLp (Wkp.value 2 Fhat)).const_smul (h ^ 2)
  have hHᵤ : (Hᵤ : E → ℝ) =ᵐ[(volume : Measure E).restrict U] H := by
    filter_upwards [Lp.coeFn_smul (h ^ 2) (Wkp.value 2 (Wkp.restrictL hUΩ 2 Fhat)),
      Wkp.value_restrictL_ae hUΩ 2 Fhat] with x hx hx'
    rw [show Hᵤ x = h ^ 2 * Wkp.value 2 (Wkp.restrictL hUΩ 2 Fhat) x from hx, hx']
  obtain ⟨u, hu, hG⟩ := hGrad hA hell hK hB hb hc (Lp.memLp (Wkp.value 0 W)) hH' hD₀ hD₁ hEq
  have hF : (eLpNorm H 2 ((volume : Measure E).restrict Ω)).toReal ≤ h ^ 2 * ‖Fhat‖ := by
    have hRead := Lp.coeFn_smul (h ^ 2) (Wkp.value 2 Fhat)
    change (eLpNorm (h ^ 2 • (Wkp.value 2 Fhat : E → ℝ)) 2
      ((volume : Measure E).restrict Ω)).toReal ≤ _
    rw [← eLpNorm_congr_ae hRead, ← Lp.norm_def, norm_smul,
      Real.norm_of_nonneg (sq_nonneg h)]
    exact mul_le_mul_of_nonneg_left (Wkp.norm_value_le 2 Fhat) (sq_nonneg h)
  have hW : (eLpNorm (Wkp.value 0 W) 2 ((volume : Measure E).restrict Ω)).toReal = ‖W‖ := by
    rw [← Lp.norm_def, Wkp.value_zero]
  refine ⟨hUΩ, u, hu, hG.trans ?_, ?_⟩
  · rw [hW, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    calc
      _ ≤ h ^ 2 * ‖Fhat‖ + D * ‖W‖ := add_le_add hF le_rfl
      _ ≤ D * (‖W‖ + h ^ 2 * ‖Fhat‖) := by
        have hp : h ^ 2 * ‖Fhat‖ ≤ D * (h ^ 2 * ‖Fhat‖) :=
          le_mul_of_one_le_left (mul_nonneg (sq_nonneg h) (norm_nonneg _)) hD
        rw [mul_add]
        linarith
  · have hWeak := hasWeakDriftEquation_of_dilatedDistribution hUΩ hA hb hc
      (Lp.memLp (Wkp.value 0 W)) hH' Czero Cdrift hZero hDrift hD₀ hD₁ hEq
      hcoeff hM hB₁ hC₁ u hu Hᵤ hHᵤ
    rw [Wkp.value_smul, neg_smul]
    exact hWeak

theorem exists_W1p_weakDrift_of_dilatedDistribution
    {Ω V U : Opens E} {x₀ : E} {r R : ℝ}
    (hV : (V : Set E) = ball x₀ R) (hU : (U : Set E) = ball x₀ r)
    (hrR : r < R) (hVΩ : closure (V : Set E) ⊆ (Ω : Set E))
    {Aₜ : E → G →L[ℝ] E} (hA : ContDiff ℝ ∞ Aₜ)
    {lo hi : ℝ}
    (hell : UniformlyEllipticOn (V : Set E) (fun x i j => transposeTestCoefficient Aₜ i j x) lo hi)
    (K B : Fin 2 → Fin 2 → ℝ≥0)
    (hK : ∀ i j, LipschitzWith (K i j) (transposeTestCoefficient Aₜ i j))
    (hB : ∀ i j x, ‖fderiv ℝ (transposeTestCoefficient Aₜ i j) x (e j)‖ ≤ (B i j : ℝ))
    (Czero Cdrift : ℝ) (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift)
    (h : ℝ) :
    let a (x : E) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => transposeTestCoefficient Aₜ i j x
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : E → E} {c : E → ℝ},
      ContDiff ℝ ∞ b → ContDiff ℝ ∞ c →
      (∀ x ∈ (Ω : Set E), |coordinateDivergence b x - c x| ≤ Czero) →
      (∀ i : Fin 2, ∀ x ∈ (Ω : Set E), |b x i| ≤ Cdrift) →
      MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ ((volume : Measure E).restrict U) →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ j x, x ∈ U → |b x j| ≤ M ∧ ‖∇ (fun y => b y j) x‖ ≤ M ∧
        ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ (fun z => b z j) y (e i)) x‖ ≤ M) →
      (∀ x ∈ U, |c x| ≤ M ∧ ‖∇ c x‖ ≤ M ∧
        ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ c y (e i)) x‖ ≤ M) →
      ∀ (W : AffineSobolevSpace Ω 0) (Fhat : AffineSobolevSpace Ω 2),
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ω →
        (∫ x in Ω, Wkp.value 0 W x * divergenceTestExpression Aₜ b c φ x) =
          ∫ x in Ω, (h ^ 2 * Wkp.value 2 Fhat x) * φ x) →
      ∃ (hUΩ : U ≤ Ω) (u : AffineSobolevSpace U 1),
        (W1p.value u : E → ℝ) =ᵐ[(volume : Measure E).restrict U] Wkp.value 0 W ∧
        ‖W1p.gradient u‖ ≤ C * (‖W‖ + h ^ 2 * ‖Fhat‖) ∧
        HasWeakDriftEquation a b c u (Wkp.value 2 ((-(h ^ 2)) • Wkp.restrictL hUΩ 2 Fhat)) := by
  intro a
  obtain ⟨C, hC, hEst⟩ := exists_W1p_weakDrift_of_dilatedDistribution_uniform
    hV hU hrR hVΩ (hi := hi) hell.pos K B Czero Cdrift hZero hDrift
  exact ⟨C, hC, hEst h hA hell hK hB⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_W1p_weakDrift_of_dilatedDistribution_uniform
#print axioms PLaplaceGenus.Wolff.exists_W1p_weakDrift_of_dilatedDistribution
