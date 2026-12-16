import RegularizedFactoredEnergyGrowth
import RegularizedFactoredFluxMemLp
import Mathlib.Analysis.Calculus.ParametricIntegral

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X : Type*} [MeasurableSpace X] {μ : Measure X}

omit [CompleteSpace E] in
private theorem aestronglyMeasurable_regularizedFactoredEnergy {s ε δ : ℝ} (hε : 0 < ε)
    {A : X → E →L[ℝ] E} (hA : AEStronglyMeasurable A μ)
    {u : X → E} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => regularizedFactoredEnergy s ε δ (A x) (u x)) μ := by
  have heval : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hAu := heval.comp_aestronglyMeasurable (hA.prodMk hu)
  have hΨ : Continuous (regularizedRadialEnergy (E := E) s ε) := by
    unfold regularizedRadialEnergy
    have hVal : Continuous (fun z : E => ε + ‖z‖ ^ 2) := continuous_const.add (continuous_norm.pow 2)
    exact ((hVal.rpow_const (fun _ => Or.inl (ne_of_gt (by positivity)))).sub continuous_const).div_const _
  exact (hΨ.comp_aestronglyMeasurable hAu).add
    (hu.norm.pow 2 |>.const_smul (δ / 2))

theorem integrable_regularizedFactoredEnergy
    {s ε δ M : ℝ} (hε : 0 < ε) (hs₀ : -1 < s) (hs₁ : s ≤ 0) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    {A : X → E →L[ℝ] E} (hA : AEStronglyMeasurable A μ) (hMA : ∀ x, ‖A x‖ ≤ M)
    {u : X → E} (hu : MemLp u 2 μ) :
    Integrable (fun x => regularizedFactoredEnergy s ε δ (A x) (u x)) μ := by
  let C := M ^ 2 * ((1 + 2 * |s|) * ε ^ s) + δ
  have hInt : Integrable (fun x => C * ‖u x‖ ^ 2) μ := hu.integrable_norm_pow (by simp) |>.const_mul C
  refine hInt.mono' (aestronglyMeasurable_regularizedFactoredEnergy hε hA hu.aestronglyMeasurable) ?_
  filter_upwards [] with x
  have he := norm_regularizedFactoredEnergy_sub_le hε hs₀ hs₁ hδ hM (A x) (hMA x) 0 (u x)
  have hz : regularizedFactoredEnergy s ε δ (A x) 0 = 0 := by
    simp [regularizedFactoredEnergy, regularizedRadialEnergy]
  rw [hz, sub_zero, norm_zero, zero_add, sub_zero, mul_assoc, ← pow_two] at he
  exact he

set_option maxHeartbeats 2800000 in
/-- First variation of the positive regularization on an L² gradient line. -/
theorem hasDerivAt_integral_regularizedFactoredEnergy
    {s ε δ M : ℝ} (hε : 0 < ε) (hs₀ : -1 < s) (hs₁ : s ≤ 0) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    {A : X → E →L[ℝ] E} (hA : AEStronglyMeasurable A μ) (hMA : ∀ x, ‖A x‖ ≤ M)
    {u v : X → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    HasDerivAt (fun t : ℝ => ∫ x, regularizedFactoredEnergy s ε δ (A x) (u x + t • v x) ∂μ)
      (∫ x, ⟪regularizedFactoredFlux s ε δ (A x) (u x), v x⟫_ℝ ∂μ) 0 := by
  let P (t : ℝ) x := u x + t • v x
  let J (t : ℝ) x := regularizedFactoredFlux s ε δ (A x) (P t x)
  let F (t : ℝ) x := regularizedFactoredEnergy s ε δ (A x) (P t x)
  let G (t : ℝ) x := ⟪J t x, v x⟫_ℝ
  let C := M ^ 2 * ((1 + 2 * |s|) * ε ^ s) + δ
  let B (x : X) := C * ((‖u x‖ + ‖v x‖) * ‖v x‖)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hPm (t : ℝ) : MemLp (P t) 2 μ := hu.add (hv.const_smul t)
  have hJ (t : ℝ) : MemLp (J t) 2 μ := memLp_regularizedFactoredFlux hε hs₁ hδ hM hA hMA (hPm t)
  have hG : AEStronglyMeasurable (G 0) μ :=
    (hJ 0).aestronglyMeasurable.inner hv.aestronglyMeasurable
  have hF (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    aestronglyMeasurable_regularizedFactoredEnergy hε hA (hPm t).aestronglyMeasurable
  have hF₀ : Integrable (F 0) μ :=
    integrable_regularizedFactoredEnergy hε hs₀ hs₁ hδ hM hA hMA (hPm 0)
  have hB : Integrable B μ := ((hu.norm.add hv.norm).integrable_mul hv.norm).const_mul C
  have hGle : ∀ᵐ x ∂μ, ∀ t ∈ ball (0 : ℝ) 1, ‖G t x‖ ≤ B x := by
    filter_upwards [] with x
    intro t ht
    have ht₁ : ‖t‖ ≤ 1 := by rw [mem_ball, dist_zero_right] at ht; exact ht.le
    have hp : ‖P t x‖ ≤ ‖u x‖ + ‖v x‖ := by
      calc
        _ ≤ ‖u x‖ + ‖t • v x‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_smul]
          exact add_le_add (le_refl ‖u x‖) ((mul_le_mul_of_nonneg_right ht₁ (norm_nonneg (v x))).trans_eq (one_mul _))
    have hJle := regularizedFactoredFlux_norm_sub_le hε hs₁ hδ hM (A x) (hMA x) 0 (P t x)
    have hJz : regularizedFactoredFlux s ε δ (A x) 0 = 0 := by
      simp [regularizedFactoredFlux, regularizedRadialFlux]
    rw [hJz, sub_zero, sub_zero] at hJle
    calc
      _ ≤ ‖J t x‖ * ‖v x‖ := norm_inner_le_norm _ _
      _ ≤ (C * (‖u x‖ + ‖v x‖)) * ‖v x‖ := mul_le_mul_of_nonneg_right
        (hJle.trans (mul_le_mul_of_nonneg_left hp hC)) (norm_nonneg _)
      _ = B x := by dsimp [B]; ring
  have hDiff : ∀ᵐ x ∂μ, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (fun r => F r x) (G t x) t := by
    filter_upwards [] with x
    intro t _
    have hP : HasDerivAt (fun r => P r x) (v x) t := by
      simpa only [P, id_eq, one_smul] using ((hasDerivAt_id t).smul_const (v x)).const_add (u x)
    exact (hasFDerivAt_regularizedFactoredEnergy hε hs₀ (A x) (P t x) (δ := δ)).comp_hasDerivAt t hP
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall hF) hF₀ hG hGle hB hDiff).2
  simpa only [F, G, J, P, zero_smul, add_zero] using h

end PLaplaceGenus

#print axioms PLaplaceGenus.integrable_regularizedFactoredEnergy
#print axioms PLaplaceGenus.hasDerivAt_integral_regularizedFactoredEnergy
