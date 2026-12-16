import RegularizedFactoredEnergyIntegral
import RegularizedRadialEnergyComparison
import L2PointwiseProductEstimate

open Filter MeasureTheory TopologicalSpace InnerProductSpace
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X : Type*} [MeasurableSpace X] {μ : Measure X}

omit [CompleteSpace E] in
private theorem Lp_two_norm_sq_eq_integral_norm_sq (v : Lp E 2 μ) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq (v x))

set_option maxHeartbeats 3500000 in
/-- The integrated regularized energy is continuous on the L² gradient space. -/
theorem continuous_integral_regularizedFactoredEnergy
    {s ε δ M : ℝ} (hε : 0 < ε) (hs₀ : -1 < s) (hs₁ : s ≤ 0) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    {A : X → E →L[ℝ] E} (hA : AEStronglyMeasurable A μ) (hMA : ∀ x, ‖A x‖ ≤ M) :
    Continuous (fun v : Lp E 2 μ => ∫ x, regularizedFactoredEnergy s ε δ (A x) (v x) ∂μ) := by
  let Ψ := fun x : X => regularizedFactoredEnergy s ε δ (A x)
  let F (v : Lp E 2 μ) := ∫ x, Ψ x (v x) ∂μ
  let C := M ^ 2 * ((1 + 2 * |s|) * ε ^ s) + δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hInt (v : Lp E 2 μ) : Integrable (fun x => Ψ x (v x)) μ :=
    integrable_regularizedFactoredEnergy hε hs₀ hs₁ hδ hM hA hMA (Lp.memLp v)
  have hLip (u v : Lp E 2 μ) : ‖F u - F v‖ ≤ C * (‖u‖ + ‖v‖) * ‖u - v‖ := by
    have hu := Lp.memLp u
    have hv := Lp.memLp v
    have hSumMem : MemLp (fun x => ‖u x‖ + ‖v x‖) 2 μ := hu.norm.add hv.norm
    have hDiffMem : MemLp (fun x => ‖u x - v x‖) 2 μ := (hu.sub hv).norm
    have h := integral_norm_mul_le_L2 hSumMem hDiffMem
    have hsum : (eLpNorm (fun x => ‖u x‖ + ‖v x‖) 2 μ).toReal ≤ ‖u‖ + ‖v‖ := by
      have htop : eLpNorm (u : X → E) 2 μ + eLpNorm (v : X → E) 2 μ ≠ ∞ :=
        ENNReal.add_ne_top.2 ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top]
      apply ENNReal.toReal_mono htop
      rw [← eLpNorm_norm (u : X → E) hu.aestronglyMeasurable,
        ← eLpNorm_norm (v : X → E) hv.aestronglyMeasurable]
      exact eLpNorm_add_le (f := fun x => ‖u x‖) (g := fun x => ‖v x‖) (by norm_num)
    have hsub : (eLpNorm (fun x => ‖u x - v x‖) 2 μ).toReal = ‖u - v‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub u v)]
      exact congrArg ENNReal.toReal (eLpNorm_norm _ (hu.sub hv).aestronglyMeasurable)
    have hProdInt := ((hu.norm.add hv.norm).integrable_mul ((hu.sub hv).norm)).const_mul C
    have hPl : (∫ x, (‖u x‖ + ‖v x‖) * ‖u x - v x‖ ∂μ) ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
      have h' : (∫ x, (‖u x‖ + ‖v x‖) * ‖u x - v x‖ ∂μ) ≤
          (eLpNorm (fun x => ‖u x‖ + ‖v x‖) 2 μ).toReal *
            (eLpNorm (fun x => ‖u x - v x‖) 2 μ).toReal := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using h
      rw [hsub] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
    calc
      _ = ‖∫ x, Ψ x (u x) - Ψ x (v x) ∂μ‖ := by dsimp [F]; rw [integral_sub (hInt u) (hInt v)]
      _ ≤ ∫ x, ‖Ψ x (u x) - Ψ x (v x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, C * ((‖u x‖ + ‖v x‖) * ‖u x - v x‖) ∂μ := by
        apply integral_mono_ae ((hInt u).sub (hInt v)).norm hProdInt
        filter_upwards [] with x
        have h := norm_regularizedFactoredEnergy_sub_le hε hs₀ hs₁ hδ hM (A x) (hMA x) (v x) (u x)
        change ‖Ψ x (u x) - Ψ x (v x)‖ ≤ C * ((‖u x‖ + ‖v x‖) * ‖u x - v x‖)
        change ‖Ψ x (u x) - Ψ x (v x)‖ ≤ (C * (‖v x‖ + ‖u x‖)) * ‖u x - v x‖ at h
        simpa only [add_comm (‖v x‖), mul_assoc] using h
      _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hPl hC
  apply continuous_iff_continuousAt.mpr
  intro v
  rw [Metric.continuousAt_iff]
  intro ε hε'
  let D := C * (2 * ‖v‖ + 1) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨min 1 (ε / D), lt_min zero_lt_one (div_pos hε' hD), fun u hu => ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hsub₁ := hu.trans_le (min_le_left _ _)
  have hsub₂ := hu.trans_le (min_le_right _ _)
  have hnorm : ‖u‖ ≤ ‖v‖ + 1 := by
    have h := norm_add_le (u - v) v
    rw [sub_add_cancel] at h
    linarith only [h, hsub₁]
  refine (hLip u v).trans_lt ?_
  have hK : C * (‖u‖ + ‖v‖) ≤ D := by
    dsimp only [D]
    have h := mul_le_mul_of_nonneg_left (show ‖u‖ + ‖v‖ ≤ 2 * ‖v‖ + 1 by linarith only [hnorm]) hC
    linarith
  exact (mul_le_mul_of_nonneg_right hK (norm_nonneg _)).trans_lt
    (by simpa only [mul_comm D] using (lt_div_iff₀ hD).mp hsub₂)

set_option maxHeartbeats 2300000 in
/-- Integration preserves the regularized energy's quadratic midpoint deficit. -/
theorem integral_regularizedFactoredEnergy_midpoint
    {s ε δ M : ℝ} (hε : 0 < ε) (hs₀ : -(1 / 2 : ℝ) ≤ s) (hs₁ : s ≤ 0)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    {A : X → E →L[ℝ] E} (hA : AEStronglyMeasurable A μ) (hMA : ∀ x, ‖A x‖ ≤ M)
    (u v : Lp E 2 μ) :
    let F (w : Lp E 2 μ) := ∫ x, regularizedFactoredEnergy s ε δ (A x) (w x) ∂μ
    F ((1 / 2 : ℝ) • (u + v)) + (δ / 8) * dist u v ^ 2 ≤ (F u + F v) / 2 := by
  intro F
  have hs : -1 < s := by linarith
  let Ψ := fun x : X => regularizedFactoredEnergy s ε δ (A x)
  let w := (1 / 2 : ℝ) • (u + v)
  let d := u - v
  have hInt (w : Lp E 2 μ) : Integrable (fun x => Ψ x (w x)) μ :=
    integrable_regularizedFactoredEnergy hε hs hs₁ hδ hM hA hMA (Lp.memLp w)
  have hD : Integrable (fun x => ‖d x‖ ^ 2) μ := (Lp.memLp d).integrable_norm_pow (by simp)
  have hEval : (w : X → E) =ᵐ[μ] fun x => (1 / 2 : ℝ) • (u x + v x) :=
    (Lp.coeFn_smul (1 / 2 : ℝ) (u + v)).trans ((Lp.coeFn_add u v).mono fun x hx =>
      congrArg ((1 / 2 : ℝ) • ·) hx)
  have hPoint : ∀ᵐ x ∂μ, Ψ x (w x) + (δ / 8) * ‖d x‖ ^ 2 ≤
      (1 / 2 : ℝ) * (Ψ x (u x) + Ψ x (v x)) := by
    filter_upwards [hEval, Lp.coeFn_sub u v] with x hw hd
    have hdx : d x = u x - v x := hd
    rw [hw, hdx]
    have h := regularizedFactoredEnergy_quadratic_midpoint (δ := δ) hε hs₀ hs₁ (A x) (u x) (v x)
    change Ψ x ((1 / 2 : ℝ) • (u x + v x)) + (δ / 8) * ‖u x - v x‖ ^ 2 ≤
      (Ψ x (u x) + Ψ x (v x)) / 2 at h
    linarith only [h]
  have h := integral_mono_ae ((hInt w).add (hD.const_mul (δ / 8)))
    (((hInt u).add (hInt v)).const_mul (1 / 2 : ℝ)) hPoint
  change (∫ x, Ψ x (w x) + (δ / 8) * ‖d x‖ ^ 2 ∂μ) ≤
    (∫ x, (1 / 2 : ℝ) * (Ψ x (u x) + Ψ x (v x)) ∂μ) at h
  rw [integral_add (hInt w) (hD.const_mul (δ / 8)), integral_const_mul,
    ← Lp_two_norm_sq_eq_integral_norm_sq, integral_const_mul, integral_add (hInt u) (hInt v)] at h
  change F w + (δ / 8) * ‖d‖ ^ 2 ≤ (1 / 2 : ℝ) * (F u + F v) at h
  rw [dist_eq_norm]
  linarith only [h]

omit [CompleteSpace E] in
/-- Positive primitive and viscosity give a lower bound throughout the square
integrable gradient space. -/
theorem integral_regularizedFactoredEnergy_nonneg
    {s ε δ : ℝ} (hε : 0 ≤ ε) (hs₀ : -1 < s) (hs₁ : s ≤ 0) (hδ : 0 ≤ δ)
    (A : X → E →L[ℝ] E) (u : Lp E 2 μ) :
    0 ≤ ∫ x, regularizedFactoredEnergy s ε δ (A x) (u x) ∂μ :=
  integral_nonneg fun x => add_nonneg (regularizedRadialEnergy_bounds hε hs₀ hs₁ (A x (u x))).1
    (mul_nonneg (div_nonneg hδ (by norm_num)) (sq_nonneg _))

end PLaplaceGenus

#print axioms PLaplaceGenus.continuous_integral_regularizedFactoredEnergy

#print axioms PLaplaceGenus.integral_regularizedFactoredEnergy_midpoint
#print axioms PLaplaceGenus.integral_regularizedFactoredEnergy_nonneg
