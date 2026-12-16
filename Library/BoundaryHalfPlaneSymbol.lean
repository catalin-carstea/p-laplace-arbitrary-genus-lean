import MetricSupport.Reconstruction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Sign

open Filter MeasureTheory Set Matrix
open scoped ComplexConjugate BigOperators

noncomputable section

namespace PLaplaceGenus

/-- The determinant factor in the half-plane symbol. The manuscript orders
coordinates as tangent, then inward normal. -/
def halfPlaneDetFactor (a b c : ℝ) : ℝ := Real.sqrt (a * c - b ^ 2)

/-- The decaying characteristic root for tangential frequency `ξ`. -/
def halfPlaneDecay (a b c ξ : ℝ) : ℂ :=
  ((halfPlaneDetFactor a b c * |ξ| : ℝ) + Complex.I * (b * ξ : ℝ)) / (c : ℂ)

/-- Tangential and inward-normal gradient multipliers in manuscript order. -/
def halfPlaneGradientSymbol (a b c ξ : ℝ) : ℂ × ℂ :=
  (Complex.I * (ξ : ℂ), -halfPlaneDecay a b c ξ)

/-- Tangential and inward-normal flux multipliers in manuscript order. -/
def halfPlaneFluxSymbol (a b c ξ : ℝ) : ℂ × ℂ :=
  let q := halfPlaneGradientSymbol a b c ξ
  ((a : ℂ) * q.1 + (b : ℂ) * q.2, (b : ℂ) * q.1 + (c : ℂ) * q.2)

/-- The complex Hermitian energy density at unit Fourier amplitude. -/
def halfPlaneEnergySymbol (a b c ξ : ℝ) : ℝ :=
  let q := halfPlaneGradientSymbol a b c ξ
  let P := halfPlaneFluxSymbol a b c ξ
  (conj q.1 * P.1 + conj q.2 * P.2).re

theorem halfPlaneDecay_mul_normalCoeff (a b c ξ : ℝ) (hc : c ≠ 0) :
    (c : ℂ) * halfPlaneDecay a b c ξ =
      (halfPlaneDetFactor a b c * |ξ| : ℝ) + Complex.I * (b * ξ : ℝ) := by
  unfold halfPlaneDecay
  rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hc : (c : ℂ) ≠ 0)]

theorem halfPlaneDecay_re (a b c ξ : ℝ) :
    (halfPlaneDecay a b c ξ).re = halfPlaneDetFactor a b c * |ξ| / c := by
  rw [halfPlaneDecay, Complex.div_ofReal_re]
  simp

theorem halfPlaneDecay_im (a b c ξ : ℝ) :
    (halfPlaneDecay a b c ξ).im = b * ξ / c := by
  rw [halfPlaneDecay, Complex.div_ofReal_im]
  simp

theorem halfPlaneDecay_re_pos {a b c ξ : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) (hξ : ξ ≠ 0) :
    0 < (halfPlaneDecay a b c ξ).re := by
  rw [halfPlaneDecay_re]
  exact div_pos (mul_pos (Real.sqrt_pos.2 hd) (abs_pos.2 hξ)) hc

/-- The root solves the characteristic polynomial with the Fourier
sign convention `∂S ↦ i ξ`. -/
theorem halfPlaneDecay_characteristic (a b c ξ : ℝ) (hc : c ≠ 0) (hd : 0 ≤ a * c - b ^ 2) :
    (c : ℂ) * halfPlaneDecay a b c ξ ^ 2
      - 2 * Complex.I * (b : ℂ) * (ξ : ℂ) * halfPlaneDecay a b c ξ
      - (a : ℂ) * (ξ : ℂ) ^ 2 = 0 := by
  let d := halfPlaneDetFactor a b c
  let lam := halfPlaneDecay a b c ξ
  have hd₂ : d ^ 2 = a * c - b ^ 2 := Real.sq_sqrt hd
  have hlam : (c : ℂ) * lam - Complex.I * (b * ξ : ℝ) = (d * |ξ| : ℝ) := by
    rw [halfPlaneDecay_mul_normalCoeff a b c ξ hc, add_sub_cancel_right]
  have hsq : ((c : ℂ) * lam - Complex.I * (b * ξ : ℝ)) ^ 2 =
      ((a : ℂ) * c - (b : ℂ) ^ 2) * (ξ : ℂ) ^ 2 := by
    rw [hlam, ← Complex.ofReal_pow, mul_pow, hd₂, sq_abs]
    push_cast
    rfl
  push_cast at hsq
  change (c : ℂ) * lam ^ 2 - 2 * Complex.I * (b : ℂ) * (ξ : ℂ) * lam -
    (a : ℂ) * (ξ : ℂ) ^ 2 = 0
  apply (mul_right_inj' (show (c : ℂ) ≠ 0 by exact_mod_cast hc)).mp
  linear_combination hsq - (b : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * Complex.I_sq

/-- In manuscript order, the inward component is the negative real
determinant multiplier. -/
theorem halfPlaneFluxSymbol_normal (a b c ξ : ℝ) (hc : c ≠ 0) :
    (halfPlaneFluxSymbol a b c ξ).2 = -(halfPlaneDetFactor a b c * |ξ| : ℝ) := by
  change (b : ℂ) * (Complex.I * ξ) + (c : ℂ) * (-halfPlaneDecay a b c ξ) = _
  rw [mul_neg, halfPlaneDecay_mul_normalCoeff a b c ξ hc]
  push_cast
  ring

theorem halfPlaneFluxSymbol_tangent (a b c ξ : ℝ) (hc : c ≠ 0) (hd : 0 ≤ a * c - b ^ 2) :
    (halfPlaneFluxSymbol a b c ξ).1 =
      (Complex.I * (halfPlaneDetFactor a b c ^ 2 * ξ : ℝ) -
        (b * halfPlaneDetFactor a b c * |ξ| : ℝ)) / (c : ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  apply (eq_div_iff hc').2
  have h := halfPlaneDecay_mul_normalCoeff a b c ξ hc
  change ((a : ℂ) * (Complex.I * ξ) + (b : ℂ) * (-halfPlaneDecay a b c ξ)) * c = _
  have hd' : ((halfPlaneDetFactor a b c : ℝ) : ℂ) ^ 2 = (a : ℂ) * c - (b : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt hd)
  push_cast at h ⊢
  linear_combination -(b : ℂ) * h - Complex.I * (ξ : ℂ) * hd'

/-- Switching to the atlas order (inward normal, tangent) puts the
outward normal flux in the negative first coordinate. -/
theorem halfPlaneFluxSymbol_outward_normal_first (a b c ξ : ℝ) (hc : c ≠ 0) :
    let P : ℂ × ℂ := (halfPlaneFluxSymbol a b c ξ).swap
    (-P.1) = (halfPlaneDetFactor a b c * |ξ| : ℝ) := by
  change -(halfPlaneFluxSymbol a b c ξ).2 = _
  rw [halfPlaneFluxSymbol_normal a b c ξ hc, neg_neg]

theorem halfPlaneEnergySymbol_eq (a b c ξ : ℝ) (hc : c ≠ 0) (hd : 0 ≤ a * c - b ^ 2) :
    halfPlaneEnergySymbol a b c ξ = 2 * halfPlaneDetFactor a b c ^ 2 * ξ ^ 2 / c := by
  let d := halfPlaneDetFactor a b c
  have hP₁ : ((halfPlaneFluxSymbol a b c ξ).1).im = d ^ 2 * ξ / c := by
    rw [halfPlaneFluxSymbol_tangent a b c ξ hc hd, Complex.div_ofReal_im]
    simp [d]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  change (conj (halfPlaneGradientSymbol a b c ξ).1 * (halfPlaneFluxSymbol a b c ξ).1 +
    conj (halfPlaneGradientSymbol a b c ξ).2 * (halfPlaneFluxSymbol a b c ξ).2).re = _
  rw [halfPlaneFluxSymbol_normal a b c ξ hc]
  simp only [halfPlaneGradientSymbol, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, one_mul, zero_add, sub_zero, zero_sub, hP₁, halfPlaneDecay_re]
  change _ = 2 * d ^ 2 * ξ ^ 2 / c
  field_simp [hc]
  calc
    _ = d ^ 2 * ξ ^ 2 + d ^ 2 * |ξ| ^ 2 := by ring
    _ = _ := by rw [sq_abs]; ring

/-- The symbol directly applies to the entries of a positive-definite
metric density. -/
theorem halfPlaneDecay_characteristic_of_posDef {C : Mat₂} (hC : C.PosDef) (ξ : ℝ) :
    let a := C 0 0
    let b := C 0 1
    let c := C 1 1
    halfPlaneDetFactor a b c = Real.sqrt C.det ∧
      (c : ℂ) * halfPlaneDecay a b c ξ ^ 2 -
        2 * Complex.I * (b : ℂ) * (ξ : ℂ) * halfPlaneDecay a b c ξ - (a : ℂ) * (ξ : ℂ) ^ 2 = 0 ∧
      (ξ ≠ 0 → 0 < (halfPlaneDecay a b c ξ).re) ∧
      -(halfPlaneFluxSymbol a b c ξ).2 = (Real.sqrt C.det * |ξ| : ℝ) := by
  intro a b c
  have hc : 0 < c := hC.diag_pos
  have hsym : C 1 0 = b := by
    simpa [b] using congrArg (fun A : Mat₂ => A 0 1) hC.isHermitian.eq
  have hdet : C.det = a * c - b ^ 2 := by
    rw [det_fin_two, hsym]
    change a * c - b * b = a * c - b ^ 2
    ring
  have hd : 0 < a * c - b ^ 2 := hdet ▸ hC.det_pos
  have heq : halfPlaneDetFactor a b c = Real.sqrt C.det := by rw [halfPlaneDetFactor, hdet]
  exact ⟨heq, halfPlaneDecay_characteristic a b c ξ hc.ne' hd.le,
    halfPlaneDecay_re_pos hc hd, by rw [halfPlaneFluxSymbol_normal a b c ξ hc.ne', neg_neg, heq]⟩

/-- The stream-function multiplier produces the flux by taking its inward
derivative and the negative of its tangential derivative. -/
def halfPlaneStreamSymbol (a b c ξ : ℝ) : ℂ :=
  -Complex.I * (halfPlaneDetFactor a b c * Real.sign ξ : ℝ)

private theorem real_sign_mul (ξ : ℝ) : Real.sign ξ * ξ = |ξ| := by
  rcases lt_trichotomy ξ 0 with hn | rfl | hp
  · simp [Real.sign_of_neg hn, abs_of_neg hn]
  · simp
  · simp [Real.sign_of_pos hp, abs_of_pos hp]

private theorem real_sign_mul_abs (ξ : ℝ) : Real.sign ξ * |ξ| = ξ := by
  rcases lt_trichotomy ξ 0 with hn | rfl | hp
  · simp [Real.sign_of_neg hn, abs_of_neg hn]
  · simp
  · simp [Real.sign_of_pos hp, abs_of_pos hp]

theorem halfPlaneStreamSymbol_derivatives (a b c ξ : ℝ) (hc : c ≠ 0)
    (hd : 0 ≤ a * c - b ^ 2) :
    (-halfPlaneDecay a b c ξ * halfPlaneStreamSymbol a b c ξ,
      -(Complex.I * (ξ : ℂ)) * halfPlaneStreamSymbol a b c ξ) =
      halfPlaneFluxSymbol a b c ξ := by
  apply Prod.ext
  · rw [halfPlaneFluxSymbol_tangent a b c ξ hc hd]
    apply (eq_div_iff (by exact_mod_cast hc : (c : ℂ) ≠ 0)).mpr
    let d := halfPlaneDetFactor a b c
    let l := halfPlaneDecay a b c ξ
    change -l * (-Complex.I * (d * Real.sign ξ : ℝ)) * c =
      Complex.I * (d ^ 2 * ξ : ℝ) - (b * d * |ξ| : ℝ)
    calc
      _ = Complex.I * (d * Real.sign ξ : ℝ) * ((c : ℂ) * l) := by ring
      _ = Complex.I * (d * Real.sign ξ : ℝ) * ((d * |ξ| : ℝ) + Complex.I * (b * ξ : ℝ)) := by
        rw [halfPlaneDecay_mul_normalCoeff a b c ξ hc]
      _ = Complex.I * (d ^ 2 : ℝ) * (Real.sign ξ * |ξ| : ℝ) +
          Complex.I ^ 2 * (b * d : ℝ) * (Real.sign ξ * ξ : ℝ) := by push_cast; ring
      _ = _ := by rw [real_sign_mul_abs, real_sign_mul, Complex.I_sq]; push_cast; ring
  · rw [halfPlaneFluxSymbol_normal a b c ξ hc]
    unfold halfPlaneStreamSymbol
    calc
      _ = Complex.I ^ 2 * (halfPlaneDetFactor a b c : ℝ) * (Real.sign ξ * ξ : ℝ) := by push_cast; ring
      _ = _ := by rw [Complex.I_sq, real_sign_mul]; push_cast; ring

theorem halfPlaneDecay_neg_frequency (a b c ξ : ℝ) :
    halfPlaneDecay a b c (-ξ) = conj (halfPlaneDecay a b c ξ) := by
  unfold halfPlaneDecay
  simp [Complex.conj_I, mul_neg, neg_mul]

theorem halfPlaneStreamSymbol_neg_frequency (a b c ξ : ℝ) :
    halfPlaneStreamSymbol a b c (-ξ) = conj (halfPlaneStreamSymbol a b c ξ) := by
  simp [halfPlaneStreamSymbol, Complex.conj_I, Real.sign_neg, mul_neg, neg_mul]


end PLaplaceGenus

#print axioms PLaplaceGenus.halfPlaneDecay_characteristic
#print axioms PLaplaceGenus.halfPlaneFluxSymbol_outward_normal_first
#print axioms PLaplaceGenus.halfPlaneEnergySymbol_eq
#print axioms PLaplaceGenus.halfPlaneDecay_characteristic_of_posDef

namespace PLaplaceGenus

/-- The Fourier mode at height `T` for prescribed amplitude `z` at zero. -/
def halfPlaneMode (a b c ξ : ℝ) (z : ℂ) (T : ℝ) : ℂ :=
  Complex.exp (-halfPlaneDecay a b c ξ * (T : ℂ)) * z

theorem halfPlaneMode_neg_frequency (a b c ξ : ℝ) (z : ℂ) (T : ℝ) :
    halfPlaneMode a b c (-ξ) (conj z) T = conj (halfPlaneMode a b c ξ z T) := by
  unfold halfPlaneMode
  rw [halfPlaneDecay_neg_frequency, map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]

theorem halfPlaneMode_norm_sq (a b c ξ : ℝ) (z : ℂ) (T : ℝ) :
    ‖halfPlaneMode a b c ξ z T‖ ^ (2 : ℕ) =
      ‖z‖ ^ (2 : ℕ) * Real.exp ((-2 * (halfPlaneDecay a b c ξ).re) * T) := by
  rw [halfPlaneMode, norm_mul, Complex.norm_exp, mul_pow, ← Real.exp_nat_mul, mul_comm]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re,
    Nat.cast_ofNat]
  congr 2
  ring

theorem halfPlaneMode_at_zero (a b c ξ : ℝ) (z : ℂ) :
    halfPlaneMode a b c ξ z 0 = z := by simp [halfPlaneMode]

/-- Integrating each frequency over the inward half-line leaves precisely
the determinant factor times its boundary `|ξ|`-energy. -/
theorem halfPlaneMode_energy_integral {a b c ξ : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) (z : ℂ) :
    let E := fun T => halfPlaneEnergySymbol a b c ξ * ‖halfPlaneMode a b c ξ z T‖ ^ (2 : ℕ)
    IntegrableOn E (Ioi (0 : ℝ)) ∧
    (∫ T in Ioi (0 : ℝ), E T) = halfPlaneDetFactor a b c * (|ξ| * ‖z‖ ^ (2 : ℕ)) := by
  intro E
  let d := halfPlaneDetFactor a b c
  have hE : E = fun T =>
      (2 * d ^ 2 * ξ ^ 2 / c * ‖z‖ ^ (2 : ℕ)) * Real.exp
        ((-2 * (halfPlaneDecay a b c ξ).re) * T) := by
    funext T
    dsimp only [E, d]
    rw [halfPlaneEnergySymbol_eq a b c ξ hc.ne' hd.le, halfPlaneMode_norm_sq, ← mul_assoc]
  rw [hE]
  by_cases hξ : ξ = 0
  · simp [hξ, IntegrableOn]
  · have hdecay : 0 < (halfPlaneDecay a b c ξ).re := halfPlaneDecay_re_pos hc hd hξ
    have hrate : -2 * (halfPlaneDecay a b c ξ).re < 0 := by linarith
    have hd₀ : d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
    refine ⟨(integrableOn_exp_mul_Ioi hrate 0).const_mul _, ?_⟩
    rw [integral_const_mul, integral_exp_mul_Ioi hrate, mul_zero, Real.exp_zero, halfPlaneDecay_re]
    change 2 * d ^ 2 * ξ ^ 2 / c * ‖z‖ ^ 2 * (-1 / (-2 * (d * |ξ| / c))) =
      d * (|ξ| * ‖z‖ ^ 2)
    rw [← sq_abs ξ]
    field_simp [hc.ne', hd₀, abs_ne_zero.mpr hξ]

/-- Fubini applied to the nonnegative Fourier energy gives the exact
two-dimensional frequency-height integral, for any amplitude of finite
boundary energy. -/
theorem halfPlane_fourier_energy_integral {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) (g : ℝ → ℂ) (hg : Measurable g)
    (hfin : Integrable (fun ξ => |ξ| * ‖g ξ‖ ^ (2 : ℕ)) volume) :
    let μ : Measure (ℝ × ℝ) := volume.prod ((volume : Measure ℝ).restrict (Ioi 0))
    let F : ℝ × ℝ → ℝ := fun q => halfPlaneEnergySymbol a b c q.1 *
      ‖halfPlaneMode a b c q.1 (g q.1) q.2‖ ^ (2 : ℕ)
    Integrable F μ ∧ (∫ q, F q ∂μ) =
      halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ) := by
  intro μ F
  have hlam : Measurable (halfPlaneDecay a b c) := by
    unfold halfPlaneDecay
    fun_prop
  have hF₁ : Measurable (fun q : ℝ × ℝ => halfPlaneEnergySymbol a b c q.1) := by
    simp_rw [halfPlaneEnergySymbol_eq a b c _ hc.ne' hd.le]
    fun_prop
  have hmode : Measurable (fun q : ℝ × ℝ => halfPlaneMode a b c q.1 (g q.1) q.2) := by
    unfold halfPlaneMode
    exact (Complex.continuous_exp.measurable.comp
      ((hlam.comp measurable_fst).neg.mul (Complex.continuous_ofReal.measurable.comp measurable_snd))).mul
        (hg.comp measurable_fst)
  have hF : Measurable F := hF₁.mul (hmode.norm.pow_const _)
  have hnonneg (q : ℝ × ℝ) : 0 ≤ F q := by
    change 0 ≤ halfPlaneEnergySymbol a b c q.1 * _
    rw [halfPlaneEnergySymbol_eq a b c _ hc.ne' hd.le]
    positivity
  have hs (ξ : ℝ) := halfPlaneMode_energy_integral (ξ := ξ) hc hd (g ξ)
  have hV : Integrable F μ := by
    change Integrable F (volume.prod ((volume : Measure ℝ).restrict (Ioi 0)))
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun ξ => (hs ξ).1, ?_⟩
    simp_rw [Real.norm_of_nonneg (hnonneg _), show
      (fun ξ : ℝ => ∫ T in Ioi (0 : ℝ), F (ξ, T)) =
        (fun ξ => halfPlaneDetFactor a b c * (|ξ| * ‖g ξ‖ ^ (2 : ℕ))) from funext fun ξ => (hs ξ).2]
    exact hfin.const_mul _
  refine ⟨hV, ?_⟩
  change (∫ q, F q ∂volume.prod ((volume : Measure ℝ).restrict (Ioi 0))) = _
  rw [integral_prod F hV, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ξ => (hs ξ).2)

end PLaplaceGenus

#print axioms PLaplaceGenus.halfPlaneMode_energy_integral
#print axioms PLaplaceGenus.halfPlane_fourier_energy_integral
#print axioms PLaplaceGenus.halfPlaneStreamSymbol_derivatives
#print axioms PLaplaceGenus.halfPlaneMode_neg_frequency
