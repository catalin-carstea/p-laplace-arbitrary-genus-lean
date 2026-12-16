import WolffH2GradientComponent
import WolffSobolevMultiplier
import WolffSemiclassicalWkpNormBounds

noncomputable section

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory TauCeti TopologicalSpace Filter
open scoped ContDiff ENNReal Gradient InnerProductSpace BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A fixed smooth cutoff is bounded in the semiclassical H² norm
for all scales at most one. -/
theorem exists_Wkp_cutoff_semiclassicalH2 {Ω : Opens E}
    {a : E → ℝ} (ha : ContDiff ℝ ∞ a) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ x ∈ Ω, |a x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ a x‖ ≤ M)
    (hsecond : ∀ i x, x ∈ Ω → ‖∇ (fun y => fderiv ℝ a y (e i)) x‖ ≤ M)
    {h : ℝ} (hh : 0 ≤ h) (h₁ : h ≤ 1) (v : AffineSobolevSpace Ω 2) :
    ∃ u : AffineSobolevSpace Ω 2,
      Wkp.value 2 u =ᵐ[(volume : Measure E).restrict Ω] (fun x => a x * Wkp.value 2 v x) ∧
        semiclassicalWkpNormSq h 2 u ≤ 112 * M ^ 2 * semiclassicalWkpNormSq h 2 v := by
  let μ : Measure E := volume
  let w : W1p μ Ω 2 := Wkp.lowerOrder 1 v
  let u : W1p μ Ω 2 := W1p.contDiffSMul a ha hM haM hgradM w
  have hu : Wkp.value 1 u =ᵐ[μ.restrict Ω] fun x => a x * Wkp.value 2 v x := by
    rw [Wkp.value_one, Wkp.value_succ, Wkp.value_one]
    exact W1p.value_contDiffSMul_ae ha hM haM hgradM w
  let a' (i : Fin 2) (x : E) := fderiv ℝ a x (e i)
  have hA' (i : Fin 2) : ContDiff ℝ ∞ (a' i) :=
    (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hA'M (i : Fin 2) (x : E) (hx : x ∈ Ω) : |a' i x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ a x).le_opNorm (e i)).trans (by
      rw [(e).norm_eq_one, mul_one, ← norm_gradient_eq_norm_fderiv]
      exact hgradM x hx)
  choose d hd hdN using fun i : Fin 2 => exists_W1p_gradient_component v (e i)
  choose P hP hPN using fun i => exists_sobolev_mul_value_norm ha hM haM hgradM
    1 le_rfl (d i)
  choose Q hQ hQN using fun i => exists_sobolev_mul_value_norm (hA' i) hM
    (hA'M i) (hsecond i) 1 le_rfl w
  let D (i : Fin 2) := P i + Q i
  have hD (i : Fin 2) : HasWeakLineDerivOn μ Ω (Wkp.value 1 u) (Wkp.value 1 (D i)) (e i) := by
    rw [Wkp.value_one u]
    refine ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (e i)).congr_ae_deriv ?_
    filter_upwards [W1p.gradient_contDiffSMul_ae ha hM haM hgradM w, hP i, hQ i, hd i,
      Lp.coeFn_add (Wkp.value 1 (P i)) (Wkp.value 1 (Q i))] with x hx hpx hqx hdx hsum
    change ⟪W1p.gradient u x, e i⟫_ℝ = Wkp.value 1 (D i) x
    have hsum' : Wkp.value 1 (D i) x = Wkp.value 1 (P i) x + Wkp.value 1 (Q i) x := by
      have he : Wkp.value 1 (D i) = Wkp.value 1 (P i) + Wkp.value 1 (Q i) := Wkp.value_add 1 _ _
      rw [he]
      exact hsum
    have hdx' : Wkp.value 1 (d i) x = ⟪W1p.gradient w x, e i⟫_ℝ := by
      rw [Wkp.value_one]
      exact hdx
    rw [hx, hsum', hpx, hqx, hdx', Wkp.value_one w,
      inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, ← inner_gradient_left, a']
    ring
  obtain ⟨U, hU, hH⟩ := exists_Wkp_succ_from_basis_derivs_highest_norm e 0 u D hD
  have hValue : Wkp.value 2 U = Wkp.value 1 u :=
    (Wkp.value_succ 1 U).trans (congrArg (Wkp.value 1) hU)
  refine ⟨U, hValue ▸ hu, ?_⟩
  let a₀ := ‖W1p.value w‖
  let a₁ := h * ‖W1p.gradient w‖
  let a₂ := h ^ 2 * ‖Wkp.iteratedGradient 1 v‖
  have ha₀ : 0 ≤ a₀ := norm_nonneg _
  have ha₁ : 0 ≤ a₁ := mul_nonneg hh (norm_nonneg _)
  have ha₂ : 0 ≤ a₂ := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hw : ‖w‖ ≤ a₀ + ‖W1p.gradient w‖ := W1p.norm_le_norm_value_add_norm_gradient w
  obtain ⟨z₀, hz₀, hz₀N⟩ := exists_sobolev_mul_value_norm ha hM haM hgradM
    0 (by decide) (W1p.value w)
  have hzu : W1p.value u = z₀ := by
    apply Lp.ext
    have hvalue : (W1p.value u : E → ℝ) =ᵐ[μ.restrict Ω]
        (fun x => a x * W1p.value w x) :=
      W1p.value_contDiffSMul_ae ha hM haM hgradM w
    have hz' : (z₀ : E → ℝ) =ᵐ[μ.restrict Ω] (fun x => a x * W1p.value w x) := by
      simpa only [Wkp.value_zero] using hz₀
    exact hvalue.trans hz'.symm
  have hU₀ : ‖W1p.value u‖ ≤ 2 * M * a₀ := by
    rw [hzu]
    exact hz₀N
  have hU₁ : h * ‖W1p.gradient u‖ ≤ 2 * M * (a₀ + a₁) := by
    have hG := (W1p.norm_gradient_le u).trans
      ((W1p.norm_contDiffSMul_le ha hM haM hgradM w).trans
        (mul_le_mul_of_nonneg_left hw (by positivity)))
    have hsmall : h * a₀ ≤ a₀ := mul_le_of_le_one_left ha₀ h₁
    calc
      _ ≤ h * (2 * M * (a₀ + ‖W1p.gradient w‖)) := mul_le_mul_of_nonneg_left hG hh
      _ = 2 * M * (h * a₀ + a₁) := by dsimp only [a₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsmall le_rfl) (by positivity)
  have hDN (i : Fin 2) : ‖D i‖ ≤
      2 * M * (a₀ + 2 * ‖W1p.gradient w‖ + ‖Wkp.iteratedGradient 1 v‖) := by
    have hdi : ‖d i‖ ≤ ‖W1p.gradient w‖ + ‖Wkp.iteratedGradient 1 v‖ := by
      simpa only [(e).norm_eq_one, one_mul] using hdN i
    have hpi := (hPN i).trans (mul_le_mul_of_nonneg_left hdi (by positivity : 0 ≤ 2 * M))
    have hqi := (hQN i).trans (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * M))
    exact (norm_add_le (P i) (Q i)).trans ((add_le_add hpi hqi).trans_eq (by ring))
  have hU₂ : h ^ 2 * ‖Wkp.iteratedGradient 1 U‖ ≤ 4 * M * (a₀ + 2 * a₁ + a₂) := by
    have hh₂ : h ^ 2 ≤ h := by nlinarith [mul_nonneg hh (sub_nonneg.mpr h₁)]
    have ha₀₂ : h ^ 2 * a₀ ≤ a₀ :=
      mul_le_of_le_one_left ha₀ (hh₂.trans h₁)
    have ha₁₂ : h ^ 2 * ‖W1p.gradient w‖ ≤ a₁ :=
      mul_le_mul_of_nonneg_right hh₂ (norm_nonneg _)
    have hHH : ‖Wkp.iteratedGradient 1 U‖ ≤
        4 * M * (a₀ + 2 * ‖W1p.gradient w‖ + ‖Wkp.iteratedGradient 1 v‖) := by
      refine hH.trans ?_
      calc
        _ ≤ ∑ _i : Fin 2, 2 * M * (a₀ + 2 * ‖W1p.gradient w‖ + ‖Wkp.iteratedGradient 1 v‖) :=
          Finset.sum_le_sum fun i _ => (Wkp.norm_iteratedGradient_le 0 (D i)).trans (hDN i)
        _ = _ := by simp only [Fin.sum_univ_two]; ring
    calc
      _ ≤ h ^ 2 * (4 * M * (a₀ + 2 * ‖W1p.gradient w‖ + ‖Wkp.iteratedGradient 1 v‖)) :=
        mul_le_mul_of_nonneg_left hHH (sq_nonneg _)
      _ = 4 * M * (h ^ 2 * a₀ + 2 * (h ^ 2 * ‖W1p.gradient w‖) + a₂) := by
        dsimp only [a₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add ha₀₂ (mul_le_mul_of_nonneg_left ha₁₂ (by norm_num : 0 ≤ (2 : ℝ)))) le_rfl)
          (by positivity)
  rw [semiclassicalWkpNormSq_two, semiclassicalWkpNormSq_two, hU]
  change ‖W1p.value u‖ ^ 2 + (h * ‖W1p.gradient u‖) ^ 2 +
    (h ^ 2 * ‖Wkp.iteratedGradient 1 U‖) ^ 2 ≤ 112 * M ^ 2 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2)
  calc
    _ ≤ (2 * M * a₀) ^ 2 + (2 * M * (a₀ + a₁)) ^ 2 +
        (4 * M * (a₀ + 2 * a₁ + a₂)) ^ 2 := by
      exact add_le_add (add_le_add
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hU₀)
        ((sq_le_sq₀ (by positivity) (by positivity)).mpr hU₁))
        ((sq_le_sq₀ (by positivity) (by positivity)).mpr hU₂)
    _ ≤ _ := by
      nlinarith only [sq_nonneg (M * (a₀ - a₁)), sq_nonneg (M * (2 * a₀ - a₁)),
        sq_nonneg (M * (a₀ - a₂)), sq_nonneg (M * (a₁ - 2 * a₂)),
        sq_nonneg (M * a₀), sq_nonneg (M * a₁), sq_nonneg (M * a₂)]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_Wkp_cutoff_semiclassicalH2
