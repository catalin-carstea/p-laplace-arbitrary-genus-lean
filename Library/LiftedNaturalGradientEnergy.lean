import NonlinearDifferenceQuotientBound
import LiftedDifferenceEnergy
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open Filter Set Function MeasureTheory
open scoped NNReal ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private theorem half_rpow_mul_self {p D : ℝ} (hD : 0 ≤ D) :
    (D ^ ((p - 2) / 2)) ^ (2 : ℕ) = D ^ (p - 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hD]
  norm_num

private theorem half_rpow_mul_base {p D : ℝ} (hp : 2 ≤ p) (hD : 0 ≤ D) :
    D ^ ((p - 2) / 2) * D = D ^ (p / 2) := by
  conv_lhs => enter [2]; rw [← Real.rpow_one D]
  rw [← Real.rpow_add_of_nonneg hD (by linarith) (by positivity)]
  congr 1
  ring

private theorem half_rpow_sq {p D : ℝ} (hD : 0 ≤ D) :
    (D ^ (p / 2)) ^ (2 : ℕ) = D ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hD]
  norm_num

private theorem aestronglyMeasurable_rpow_nonnegative
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {D : α → ℝ}
    (hD : AEStronglyMeasurable D μ) {r : ℝ} (hr : 0 ≤ r) :
    AEStronglyMeasurable (fun x => D x ^ r) μ :=
  ((Real.continuous_rpow_const hr).comp_aestronglyMeasurable hD)

private theorem integrable_rpow_of_memLp
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {D : α → ℝ} {p : ℝ} (hp : 0 < p)
    (hD : MemLp D (ENNReal.ofReal p) μ) (hD₀ : ∀ x, 0 ≤ D x) :
    Integrable (fun x => D x ^ p) μ := by
  apply memLp_one_iff_integrable.1
  refine (hD.norm_rpow (ENNReal.ofReal_ne_zero_iff.2 hp) ENNReal.ofReal_ne_top).ae_eq ?_
  exact Eventually.of_forall fun x => by simp [Real.norm_of_nonneg (hD₀ x), hp.le]

/-- Absorption of the translated weak equation controls the natural
gradient on the cutoff region. The two terms on the right are the
p-energies of the raw gradients and of the value difference quotient. -/
theorem integrable_lifted_naturalGradient_difference_energy_le
    {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p c C τ M : ℝ} (hp : 2 ≤ p) (hc : 0 < c) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    {v w J g b : α → E} {η d : α → ℝ}
    (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ)
    (hηm : AEStronglyMeasurable η μ) (hg : AEStronglyMeasurable g μ)
    (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (_hM : 0 ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M)
    (hD : MemLp (fun x => ‖v x‖ + ‖w x‖) (ENNReal.ofReal p) μ)
    (hd : MemLp d (ENNReal.ofReal p) μ)
    (hb : MemLp b (ENNReal.ofReal p) μ)
    (hgrowth : ∀ᵐ x ∂μ,
      let D := ‖v x‖ + ‖w x‖
      let W := D ^ ((p - 2) / 2)
      let X := W * ‖w x - v x‖
      let Y := τ * D ^ (p / 2)
      c * X^2 - C * X * Y ≤ ⟪J x, w x - v x⟫_ℝ ∧ ‖J x‖ ≤ C * W * (X + Y))
    (hJ : Integrable (fun x =>
      (η x)^2 * ⟪J x, (w x - v x) - τ • b x⟫_ℝ + 2 * η x * (τ * d x) * ⟪J x, g x⟫_ℝ) μ)
    (htest : ∫ x, ((η x)^2 * ⟪J x, (w x - v x) - τ • b x⟫_ℝ +
      2 * η x * (τ * d x) * ⟪J x, g x⟫_ℝ) ∂μ = 0) :
    let s := (p - 2) / 2
    let D := fun x => ‖v x‖ + ‖w x‖
    let N := fun x => η x • (radialGradientPower s (w x) - radialGradientPower s (v x))
    Integrable (fun x => ‖N x‖^2) μ ∧
      c / 2 * (∫ x, ‖N x‖^2 ∂μ) ≤
        ((1 + s)^2 * (4 * C^2 / c + 2 * C) * τ^2) *
          ((4 + M^2) * (∫ x, D x ^ p ∂μ) + M^2 * (∫ x, |d x| ^ p ∂μ) + 2 * ∫ x, ‖b x‖ ^ p ∂μ) := by
  intro s D N
  have hs : 0 ≤ s := by dsimp [s]; linarith
  let W := fun x => D x ^ s
  let X := fun x => W x * ‖w x - v x‖
  let Y := fun x => τ * D x ^ (p / 2)
  let fX := fun x => (η x * X x)^2
  let fY := fun x => (η x * (Y x + W x * ‖τ • b x‖))^2
  let fZ := fun x => (W x * |τ * d x| * ‖g x‖)^2
  let G := fun x => D x ^ p
  let B := fun x => |d x| ^ p
  let L := fun x => ‖b x‖ ^ p
  have hD₀ (x : α) : 0 ≤ D x := by dsimp [D]; positivity
  have hW₀ (x : α) : 0 ≤ W x := Real.rpow_nonneg (hD₀ x) _
  have hDA := hD.aestronglyMeasurable
  have hWA := aestronglyMeasurable_rpow_nonnegative hDA hs
  have hGA : Integrable G μ :=
    integrable_rpow_of_memLp (by linarith) hD hD₀
  have hBA : Integrable B μ := by
    simpa only [B, Real.norm_eq_abs, ENNReal.toReal_ofReal (show 0 ≤ p by linarith)] using
      (memLp_one_iff_integrable.1 (hd.norm_rpow (by apply ENNReal.ofReal_ne_zero_iff.2; linarith)
        ENNReal.ofReal_ne_top))
  have hX (x : α) : fX x ≤ G x := by
    have hRaw := norm_sub_le (w x) (v x)
    have hz : η x * X x ≤ D x ^ (p / 2) := by
      calc
        _ ≤ 1 * X x := mul_le_mul_of_nonneg_right (hη x).2 (by dsimp [X]; positivity)
        _ ≤ W x * D x := by
          simp only [one_mul, X]
          apply mul_le_mul_of_nonneg_left _ (hW₀ x)
          simpa only [D, add_comm] using hRaw
        _ = _ := half_rpow_mul_base hp (hD₀ x)
    change (η x * X x)^2 ≤ _
    rw [show G x = (D x ^ (p / 2)) ^ (2 : ℕ) from (half_rpow_sq (hD₀ x)).symm]
    exact pow_le_pow_left₀ (mul_nonneg (hη x).1 (mul_nonneg (hW₀ x) (norm_nonneg _))) hz 2
  have hLA : Integrable L μ := integrable_rpow_of_memLp (by linarith) hb.norm (fun x => norm_nonneg _)
  have hY (x : α) : fY x ≤ (2 * τ^2) * (2 * G x + L x) := by
    let V := D x ^ (p / 2)
    let U := W x * ‖b x‖
    have hV : 0 ≤ V := Real.rpow_nonneg (hD₀ x) _
    have hU : 0 ≤ U := mul_nonneg (hW₀ x) (norm_nonneg _)
    have hz : η x * (Y x + W x * ‖τ • b x‖) ≤ τ * (V + U) := by
      rw [norm_smul, Real.norm_of_nonneg hτ]
      dsimp only [Y, V, U]
      calc
        _ ≤ 1 * (τ * D x ^ (p / 2) + W x * (τ * ‖b x‖)) := by
          exact mul_le_mul_of_nonneg_right (hη x).2 (by
            exact add_nonneg (mul_nonneg hτ hV) (mul_nonneg (hW₀ x) (mul_nonneg hτ (norm_nonneg _))))
        _ = _ := by ring
    have hvs : V^2 = G x := half_rpow_sq (hD₀ x)
    have hus : U^2 ≤ G x + L x := by
      change (W x * ‖b x‖)^2 ≤ _
      rw [mul_pow, show W x ^ (2 : ℕ) = D x ^ (p - 2) from half_rpow_mul_self (hD₀ x)]
      exact weighted_square_le_add_rpow hp (hD₀ x) (norm_nonneg _)
    have hsum : (V + U)^2 ≤ 2 * (2 * G x + L x) := by
      nlinarith only [hvs, hus, sq_nonneg (V-U)]
    calc
      _ ≤ (τ * (V + U))^2 := pow_le_pow_left₀ (by
        exact mul_nonneg (hη x).1 (add_nonneg (mul_nonneg hτ hV)
          (mul_nonneg (hW₀ x) (norm_nonneg _)))) hz 2
      _ = τ^2 * (V + U)^2 := mul_pow _ _ _
      _ ≤ τ^2 * (2 * (2 * G x + L x)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = _ := by ring
  have hZ (x : α) : fZ x ≤ (τ^2 * M^2) * (G x + B x) := by
    have hg' := hgM x
    have hProd : (W x * |τ * d x| * ‖g x‖)^2 ≤ (W x * |τ * d x| * M)^2 := by
      gcongr
    have hcalc : (W x * |τ * d x| * M)^2 =
        (τ^2 * M^2) * (D x ^ (p - 2) * |d x|^2) := by
      rw [abs_mul, abs_of_nonneg hτ, mul_pow, mul_pow, mul_pow,
        show W x ^ (2 : ℕ) = D x ^ (p - 2) from half_rpow_mul_self (hD₀ x)]
      ring
    exact hProd.trans (hcalc.trans_le (mul_le_mul_of_nonneg_left
      (weighted_square_le_add_rpow hp (hD₀ x) (abs_nonneg _)) (by positivity)))
  have hXi : Integrable fX μ := hGA.mono'
    ((hηm.mul (hWA.mul (hw.sub hv).norm)).pow 2) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hX x)
  have hYL : Integrable (fun x => (2 * τ^2) * (2 * G x + L x)) μ :=
    ((hGA.const_mul 2).add hLA).const_mul (2 * τ^2)
  have hYi : Integrable fY μ := hYL.mono'
    ((hηm.mul ((aestronglyMeasurable_const.mul
      (aestronglyMeasurable_rpow_nonnegative hDA (by linarith))).add
        (hWA.mul (hb.aestronglyMeasurable.const_smul τ).norm))).pow 2)
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hY x)
  have hZi : Integrable fZ μ := ((hGA.add hBA).const_mul (τ^2 * M^2)).mono'
    ((hWA.mul (continuous_abs.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const (b := τ)).mul hd.aestronglyMeasurable)) |>.mul hg.norm).pow 2)
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hZ x)
  let T := 4 * C^2 / c + 2 * C
  let I := fun x => (η x)^2 * ⟪J x, (w x - v x) - τ • b x⟫_ℝ +
    2 * η x * (τ * d x) * ⟪J x, g x⟫_ℝ
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hlow : (∫ x, (c / 2) * fX x - T * (fY x + fZ x) ∂μ) ≤ ∫ x, I x ∂μ := by
    apply integral_mono_ae ((hXi.const_mul (c / 2)).sub ((hYi.add hZi).const_mul T)) hJ
    filter_upwards [hgrowth] with x hx
    exact lifted_difference_test_pointwise_bound hc hC (hη x).1 (hW₀ x) hx.1 hx.2
  have hIntI : (∫ x, I x ∂μ) = 0 := htest
  rw [integral_sub (f := fun x => (c / 2) * fX x) (g := fun x => T * (fY x + fZ x)) (hXi.const_mul (c / 2)) ((hYi.add hZi).const_mul T),
    integral_const_mul, integral_const_mul, integral_add (f := fY) (g := fZ) hYi hZi] at hlow
  have hmain : c / 2 * (∫ x, fX x ∂μ) ≤ T * ((∫ x, fY x ∂μ) + ∫ x, fZ x ∂μ) :=
    sub_nonpos.mp (hlow.trans_eq hIntI)
  have hYI := integral_mono hYi hYL hY
  have hZI := integral_mono hZi ((hGA.add hBA).const_mul (τ^2 * M^2)) hZ
  have hIY : (∫ x, fY x ∂μ) ≤ (2 * τ^2) * (2 * (∫ x, G x ∂μ) + ∫ x, L x ∂μ) := by
    refine hYI.trans_eq ?_
    rw [integral_const_mul, integral_add (f := fun x => 2 * G x) (g := L) (hGA.const_mul 2) hLA, integral_const_mul]
  have hIZ : (∫ x, fZ x ∂μ) ≤ (τ^2 * M^2) * ((∫ x, G x ∂μ) + ∫ x, B x ∂μ) := by
    refine hZI.trans_eq ?_
    rw [integral_const_mul]
    congr 1
    simpa only [Pi.add_apply] using integral_add hGA hBA
  have hN (x : α) : ‖N x‖ ^ 2 ≤ (1 + s)^2 * fX x := by
    change ‖η x • _‖ ^ 2 ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hη x).1, ← mul_pow]
    have hh := norm_radialGradientPower_sub_le hs (v x) (w x)
    have hz : η x * ‖radialGradientPower s (w x) - radialGradientPower s (v x)‖ ≤
        (1 + s) * (η x * X x) := by
      convert mul_le_mul_of_nonneg_left hh (hη x).1 using 1
      dsimp [X, W, D]
      ring
    exact pow_le_pow_left₀ (mul_nonneg (hη x).1 (norm_nonneg _)) hz 2
  have hNi : Integrable (fun x => ‖N x‖^2) μ := by
    refine (hXi.const_mul ((1 + s)^2)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hcont := continuous_radialGradientPower (E := E) (by linarith : -1 < s)
      exact (((hηm.smul ((hcont.comp_aestronglyMeasurable hw).sub
        (hcont.comp_aestronglyMeasurable hv))).norm).pow 2)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hN x
  refine ⟨hNi, ?_⟩
  have hIN := (integral_mono hNi (hXi.const_mul ((1 + s)^2)) hN).trans_eq (integral_const_mul _ _)
  have hC₀ : 0 ≤ 4 * C^2 / c + 2 * C := by positivity
  calc
    _ ≤ c / 2 * ((1 + s)^2 * ∫ x, fX x ∂μ) :=
      mul_le_mul_of_nonneg_left hIN (by positivity)
    _ = (1 + s)^2 * (c / 2 * ∫ x, fX x ∂μ) := by ring
    _ ≤ (1 + s)^2 * ((4 * C^2 / c + 2 * C) * ((∫ x, fY x ∂μ) + ∫ x, fZ x ∂μ)) :=
      mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    _ ≤ (1 + s)^2 * ((4 * C^2 / c + 2 * C) *
        ((2 * τ^2) * (2 * (∫ x, G x ∂μ) + ∫ x, L x ∂μ) + (τ^2 * M^2) * ((∫ x, G x ∂μ) + ∫ x, B x ∂μ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hIY hIZ) hC₀) (sq_nonneg _)
    _ = _ := by dsimp [G, B, L]; ring

end PLaplaceGenus

#print axioms PLaplaceGenus.integrable_lifted_naturalGradient_difference_energy_le
