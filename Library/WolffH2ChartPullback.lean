import WolffH2GradientComponent
import WolffHessianComponents
import WolffSobolevMultiplier
import WolffSemiclassicalWkpNormBounds
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

noncomputable section

set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Gradient InnerProductSpace ContDiff BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A squared norm bound in terms of the specified Jacobian floor and
first and second jet bounds. -/
def H2ChartPullbackBound (L c M : ℝ) : ℝ :=
  let J := c⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal
  let D := max 1 L * J
  let B := 16 * M * D
  J ^ 2 + 2 * D ^ 2 + 2 * B ^ 2

/-- A smooth coordinate change with bounded first and second derivatives
and a positive Jacobian floor preserves W²,². The estimate is uniform in
the semiclassical parameter and retains the original value pullback. -/
theorem exists_H2_chart_pullback_with_bound {U V : Opens E}
    (Φ : E → E) (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : InjOn Φ U) (hmaps : MapsTo Φ U V)
    {L c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)
    (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)
    (hcoef : ∀ i j : Fin 2, ∀ x ∈ U, let a (y : E) := (fderiv ℝ Φ y (e j)) i
      |a x| ≤ M ∧ ‖∇ a x‖ ≤ M) :
    0 ≤ H2ChartPullbackBound L c M ∧ ∀ (h : ℝ), 0 ≤ h → h ≤ 1 →
      ∀ u : AffineSobolevSpace V 2, ∃ v : AffineSobolevSpace U 2,
        (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
          (Wkp.value 2 u : E → ℝ) ∘ Φ ∧
        semiclassicalWkpNormSq h 2 v ≤ H2ChartPullbackBound L c M * semiclassicalWkpNormSq h 2 u := by
  let μ : Measure E := volume
  let J := c⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal
  let D := max 1 L * J
  let B := 16 * M * D
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨by unfold H2ChartPullbackBound; positivity, ?_⟩
  intro h hh h₁ u
  let w : W1p μ V 2 := Wkp.lowerOrder 1 u
  have hΦd : DifferentiableOn ℝ Φ (U : Set E) := (hΦ.differentiable (by simp)).differentiableOn
  let P : W1p μ V 2 →L[ℝ] W1p μ U 2 :=
    W1p.compL Φ (by norm_num) hΦd hinj hmaps hL hc hdet
  let z := P w
  have hPJ (g : W1p μ V 2) : ‖P g‖ ≤ D * ‖g‖ :=
    W1p.norm_compL_le Φ (by norm_num) hΦd hinj hmaps hL hc hdet g
  have hVal (g : W1p μ V 2) : (W1p.value (P g) : E → ℝ) =ᵐ[μ.restrict U]
      (W1p.value g : E → ℝ) ∘ Φ :=
    W1p.value_compL_ae Φ (by norm_num) hΦd hinj hmaps hL hc hdet g
  have hGrad : (W1p.gradient z : E → E) =ᵐ[μ.restrict U]
      (fun x => (fderiv ℝ Φ x).adjoint (W1p.gradient w (Φ x))) :=
    W1p.gradient_compL_ae Φ (by norm_num) hΦd hinj hmaps hL hc hdet w
  have hmeas := hΦ.continuous.aemeasurable (μ := μ.restrict U)
  have hMap := map_restrict_le_smul_restrict_of_differentiableOn μ U.isOpen hΦd hinj hmaps hc hdet
  have hAC := Measure.absolutelyContinuous_of_le_smul hMap
  have hzN : ‖W1p.value z‖ ≤ J * ‖W1p.value w‖ := by
    have he := eLpNorm_comp_le_of_map_le_smul (g := (W1p.value w : E → ℝ)) hmeas hMap 2
    let j := (ENNReal.ofReal c)⁻¹ ^ ((1 / (2 : ℝ≥0∞)).toReal)
    have hjfin : j ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne')
    have hj : j.toReal = J := by
      dsimp only [j, J]
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le]
    have htot := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hjfin (Lp.memLp (W1p.value w)).eLpNorm_lt_top.ne) he
    rw [← eLpNorm_congr_ae (hVal w), ← Lp.norm_def, ENNReal.toReal_mul, hj, ← Lp.norm_def] at htot
    exact htot
  choose g hg hgn using fun i : Fin 2 => exists_W1p_gradient_component u (e i)
  let a (i j : Fin 2) (x : E) := (fderiv ℝ Φ x (e j)) i
  have ha (i j : Fin 2) : ContDiff ℝ ∞ (a i j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      ((hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hgPull (i : Fin 2) : (W1p.value (P (g i)) : E → ℝ) =ᵐ[μ.restrict U]
      (fun x => ⟪W1p.gradient w (Φ x), e i⟫_ℝ) :=
    (hVal (g i)).trans (ae_comp_of_map_absolutelyContinuous hmeas hAC (hg i))
  choose p hp hpn using fun i j => exists_sobolev_mul_value_norm (ha i j) hM
    (fun x hx => (hcoef i j x hx).1) (fun x hx => (hcoef i j x hx).2)
    1 (by norm_num) (P (g i))
  let d (j : Fin 2) : W1p μ U 2 := ∑ i, p i j
  have hd (j : Fin 2) : (W1p.value (d j) : E → ℝ) =ᵐ[μ.restrict U]
      (fun x => ⟪W1p.gradient z x, e j⟫_ℝ) := by
    have hs := Wkp.value_finsetSum_ae (mu := μ) (Omega := U) (p := (2 : ℝ≥0∞))
      1 Finset.univ (fun i => p i j)
    rw [Wkp.value_one] at hs
    filter_upwards [hs, hGrad, Filter.eventually_all.2 (fun i => hp i j),
      Filter.eventually_all.2 hgPull] with x hs hg hp hg'
    rw [show W1p.value (d j) x = _ from hs, hg, ContinuousLinearMap.adjoint_inner_left,
      ← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [hp i, Wkp.value_one, hg' i, EuclideanSpace.basisFun_inner]
    change a i j x * ⟪W1p.gradient w (Φ x), e i⟫_ℝ =
      ⟪W1p.gradient w (Φ x), e i⟫_ℝ * a i j x
    exact mul_comm (a i j x) _
  let H (i j : Fin 2) := (innerSL ℝ (e i)).compLp (W1p.gradient (d j))
  have hH (i j : Fin 2) : HasWeakLineDerivOn μ U (fun x => ⟪W1p.gradient z x, e j⟫_ℝ)
      (H i j) (e i) := by
    apply (((W1p.hasWeakFDerivOn (d j)).hasWeakLineDerivOn (e i)).congr_ae (hd j)).congr_ae_deriv
    filter_upwards [(innerSL ℝ (e i)).coeFn_compLp (W1p.gradient (d j))] with x hx
    simpa only [innerSL_apply_apply, real_inner_comm] using hx.symm
  obtain ⟨v, hv, hHv⟩ := exists_W2p_of_component_derivatives (EuclideanSpace.basisFun (Fin 2) ℝ) z H hH
  have hzG : ‖W1p.gradient z‖ ≤ D * (‖W1p.value w‖ + ‖W1p.gradient w‖) := by
    exact (W1p.norm_gradient_le z).trans ((hPJ w).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_le_norm_value_add_norm_gradient w) hD))
  have hn (i j : Fin 2) : ‖H i j‖ ≤ (4 * M * D) *
      (‖W1p.gradient w‖ + ‖Wkp.iteratedGradient 1 u‖) := by
    have hHn : ‖H i j‖ ≤ ‖W1p.gradient (d j)‖ := by
      simpa only [H, innerSL_apply_norm, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, one_mul]
        using (innerSL ℝ (e i)).norm_compLp_le (W1p.gradient (d j))
    refine (hHn.trans (W1p.norm_gradient_le (d j))).trans ?_
    change ‖∑ i : Fin 2, p i j‖ ≤ _
    calc
      _ ≤ ∑ i, ‖p i j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 2, (2 * M) * (D * (‖W1p.gradient w‖ + ‖Wkp.iteratedGradient 1 u‖)) :=
        Finset.sum_le_sum fun i _ => (hpn i j).trans (mul_le_mul_of_nonneg_left
          ((hPJ (g i)).trans (mul_le_mul_of_nonneg_left (by
            simpa only [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, one_mul] using hgn i) hD))
          (by positivity))
      _ = _ := by simp; ring
  have hvH : ‖Wkp.iteratedGradient 1 v‖ ≤ B *
      (‖W1p.gradient w‖ + ‖Wkp.iteratedGradient 1 u‖) := by
    refine hHv.trans ?_
    calc
      _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2,
          (4 * M * D) * (‖W1p.gradient w‖ + ‖Wkp.iteratedGradient 1 u‖) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hn i j
      _ = _ := by simp [B]; ring
  refine ⟨v, ?_, ?_⟩
  · rw [Wkp.value_succ, hv, Wkp.value_one, Wkp.value_succ, Wkp.value_one]
    exact hVal w
  rw [semiclassicalWkpNormSq_two, semiclassicalWkpNormSq_two, hv]
  let a₀ := ‖W1p.value w‖
  let a₁ := h * ‖W1p.gradient w‖
  let a₂ := h ^ 2 * ‖Wkp.iteratedGradient 1 u‖
  have heG : h * ‖W1p.gradient z‖ ≤ D * (a₀ + a₁) := by
    dsimp only [a₀, a₁]
    refine (mul_le_mul_of_nonneg_left hzG hh).trans ?_
    have he := mul_le_of_le_one_left (norm_nonneg (W1p.value w)) h₁
    nlinarith [mul_nonneg hD (sub_nonneg.mpr he)]
  have heH : h ^ 2 * ‖Wkp.iteratedGradient 1 v‖ ≤ B * (a₁ + a₂) := by
    dsimp only [a₁, a₂]
    refine (mul_le_mul_of_nonneg_left hvH (sq_nonneg h)).trans ?_
    have he : h ^ 2 ≤ h := by nlinarith
    have he' := mul_le_mul_of_nonneg_right he (norm_nonneg (W1p.gradient w))
    nlinarith [mul_nonneg hB (sub_nonneg.mpr he')]
  change ‖W1p.value z‖ ^ 2 + (h * ‖W1p.gradient z‖) ^ 2 +
    (h ^ 2 * ‖Wkp.iteratedGradient 1 v‖) ^ 2 ≤
      (J ^ 2 + 2 * D ^ 2 + 2 * B ^ 2) * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2)
  calc
    _ ≤ (J * a₀) ^ 2 + (D * (a₀ + a₁)) ^ 2 + (B * (a₁ + a₂)) ^ 2 := by
      exact add_le_add (add_le_add ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hzN)
        ((sq_le_sq₀ (by positivity) (by positivity)).mpr heG))
        ((sq_le_sq₀ (by positivity) (by positivity)).mpr heH)
    _ ≤ _ := by
      nlinarith [sq_nonneg (D * (a₀ - a₁)), sq_nonneg (B * (a₁ - a₂)),
        sq_nonneg (J * a₁), sq_nonneg (J * a₂), sq_nonneg (D * a₂), sq_nonneg (B * a₀)]

theorem exists_H2_chart_pullback {U V : Opens E}
    (Φ : E → E) (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : InjOn Φ U) (hmaps : MapsTo Φ U V)
    {L c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)
    (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)
    (hcoef : ∀ i j : Fin 2, ∀ x ∈ U, let a (y : E) := (fderiv ℝ Φ y (e j)) i
      |a x| ≤ M ∧ ‖∇ a x‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 ≤ h → h ≤ 1 →
      ∀ u : AffineSobolevSpace V 2, ∃ v : AffineSobolevSpace U 2,
        (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
          (Wkp.value 2 u : E → ℝ) ∘ Φ ∧
        semiclassicalWkpNormSq h 2 v ≤ C * semiclassicalWkpNormSq h 2 u :=
  ⟨H2ChartPullbackBound L c M, exists_H2_chart_pullback_with_bound Φ hΦ hinj hmaps hc hM hL hdet hcoef⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_H2_chart_pullback
