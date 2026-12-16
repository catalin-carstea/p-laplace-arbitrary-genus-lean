import BoundaryHalfPlaneLocalized

open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- The inverse SPD matrix energy on a flux pair in tangent/inward order. -/
def halfPlaneDualEnergyDensity (a b c : ℝ) (P : ℂ × ℂ) : ℝ :=
  (c * ‖P.1‖ ^ (2 : ℕ) - 2 * b * (conj P.1 * P.2).re + a * ‖P.2‖ ^ (2 : ℕ)) /
    (a * c - b ^ 2)

theorem halfPlaneDualEnergyDensity_rotated {a b c : ℝ} (hc : 0 < c)
    (hd : 0 ≤ a * c - b ^ 2) (S T : ℂ) :
    halfPlaneDualEnergyDensity a b c (T, -S) =
      (‖((halfPlaneDetFactor a b c / Real.sqrt c : ℝ) : ℂ) * S‖ ^ (2 : ℕ) +
        ‖(Real.sqrt c : ℂ) * (T + ((b / c : ℝ) : ℂ) * S)‖ ^ (2 : ℕ)) /
        (a * c - b ^ 2) := by
  have hS : ‖((halfPlaneDetFactor a b c / Real.sqrt c : ℝ) : ℂ) * S‖ ^ (2 : ℕ) =
      (a * c - b ^ 2) / c * ‖S‖ ^ (2 : ℕ) := by
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      halfPlaneDetFactor, Real.sq_sqrt hd, Real.sq_sqrt hc.le]
  have hT : ‖(Real.sqrt c : ℂ) * (T + ((b / c : ℝ) : ℂ) * S)‖ ^ (2 : ℕ) =
      c * ‖T + ((b / c : ℝ) : ℂ) * S‖ ^ (2 : ℕ) := by
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc.le]
  rw [hS, hT, halfPlaneDualEnergyDensity]
  congr 1
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im]
  field_simp
  ring

theorem measurable_streamSymbol (a b c : ℝ) : Measurable (halfPlaneStreamSymbol a b c) := by
  have hsign : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
  exact (Complex.continuous_ofReal.measurable.comp (hsign.const_mul _)).const_mul _

private theorem norm_streamSymbol_le (a b c ξ : ℝ) :
    ‖halfPlaneStreamSymbol a b c ξ‖ ≤ halfPlaneDetFactor a b c := by
  have hd : 0 ≤ halfPlaneDetFactor a b c := Real.sqrt_nonneg _
  have hs : |Real.sign ξ| ≤ 1 := by
    rcases Real.sign_apply_eq ξ with h | h | h <;> rw [h] <;> norm_num
  rw [halfPlaneStreamSymbol, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
  exact mul_le_of_le_one_right hd hs

private theorem norm_streamSymbol_eq (a b c : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖halfPlaneStreamSymbol a b c ξ‖ = halfPlaneDetFactor a b c := by
  have hd : 0 ≤ halfPlaneDetFactor a b c := Real.sqrt_nonneg _
  have hs : |Real.sign ξ| = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero ξ hξ with h | h <;> rw [h] <;> norm_num
  rw [halfPlaneStreamSymbol, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd, hs, mul_one]

theorem integrable_streamSymbol_mul (a b c : ℝ) {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable (fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ) := by
  refine (hg.norm.const_mul (halfPlaneDetFactor a b c)).mono'
    ((measurable_streamSymbol a b c).aestronglyMeasurable.mul hg.1)
    (Eventually.of_forall fun ξ => ?_)
  simpa only [Pi.mul_apply, norm_mul] using
    mul_le_mul_of_nonneg_right (norm_streamSymbol_le a b c ξ) (norm_nonneg (g ξ))

private theorem weighted_streamSymbol_sq {a b c : ℝ} (hd : 0 ≤ a * c - b ^ 2)
    (g : ℝ → ℂ) (ξ : ℝ) :
    |ξ| * ‖halfPlaneStreamSymbol a b c ξ * g ξ‖ ^ (2 : ℕ) =
      (a * c - b ^ 2) * (|ξ| * ‖g ξ‖ ^ (2 : ℕ)) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  rw [norm_mul, mul_pow, norm_streamSymbol_eq a b c hξ,
    show halfPlaneDetFactor a b c ^ 2 = a * c - b ^ 2 from Real.sq_sqrt hd]
  ring

/-- Rotated derivative of the compactly supported stream, in tangent/inward order. -/
def halfPlaneCutoffStreamFlux (a b c : ℝ) (g : ℝ → ℂ) (R S T : ℝ) : ℂ × ℂ :=
  let m := fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ
  let dS := deriv (fun s => halfPlaneCutoffExtension a b c m R s T) S
  let dT := deriv (fun t => halfPlaneCutoffExtension a b c m R S t) T
  (dT, -dS)

theorem halfPlaneCutoffStreamFlux_outward_at_zero_unchanged {a b c R : ℝ} (hc : 0 < c)
    (hR : 0 < R) {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    {S : ℝ} (hS : |S| < R) :
    -(halfPlaneCutoffStreamFlux a b c g R S 0).2 =
      deriv (fun s => halfPlaneStreamExtension a b c g s 0) S := by
  have hgS' : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) *
      (halfPlaneStreamSymbol a b c ξ * g ξ)) := by
    simpa only [mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgS
  simp only [halfPlaneCutoffStreamFlux, neg_neg]
  exact halfPlaneCutoffStream_outward_unchanged hc hR (integrable_streamSymbol_mul a b c hg)
    hgS' le_rfl (by simpa only [abs_zero] using hR) hS

/-- The inverse-matrix weighted cost of the compactly supported dual stream
converges to the same determinant-weighted energy as the primal cutoff potential. -/
theorem halfPlaneCutoffStreamFlux_energy_tendsto {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : Integrable g)
    (hg₂ : MemLp g 2 volume)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (hfin : Integrable (fun ξ => |ξ| * ‖g ξ‖ ^ (2 : ℕ))) :
    Tendsto (fun R => ∫ q : ℝ × ℝ, halfPlaneDualEnergyDensity a b c
      (halfPlaneCutoffStreamFlux a b c g R q.2 q.1) ∂halfPlaneMeasure) atTop
      (𝓝 (halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ))) := by
  let m := fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ
  have hm : Measurable m := (measurable_streamSymbol a b c).mul hg
  have hm₁ : Integrable m := integrable_streamSymbol_mul a b c hg₁
  have hm₂ : MemLp m 2 volume := by
    have h := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg₂
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    refine (h.const_mul (halfPlaneDetFactor a b c ^ 2)).mono'
      (hm.norm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [m]
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_streamSymbol_le a b c ξ) 2) (sq_nonneg _)
  have hmS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgS
  have hmT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgT
  have hmfin : Integrable (fun ξ => |ξ| * ‖m ξ‖ ^ (2 : ℕ)) := by
    simpa only [m, weighted_streamSymbol_sq hd.le] using hfin.const_mul (a * c - b ^ 2)
  have h := (halfPlaneCutoffExtension_energy_tendsto hc hd hm hm₁ hm₂ hmS hmT hmfin).div_const
    (a * c - b ^ 2)
  have hlim : (halfPlaneDetFactor a b c * (∫ ξ, |ξ| * ‖m ξ‖ ^ (2 : ℕ))) /
      (a * c - b ^ 2) = halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ) := by
    simp_rw [m, weighted_streamSymbol_sq hd.le, integral_const_mul]
    field_simp
  rw [hlim] at h
  apply h.congr'
  apply Eventually.of_forall
  intro R
  dsimp only
  rw [← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    simp only [halfPlaneCutoffStreamFlux, halfPlaneDualEnergyDensity_rotated hc hd.le,
      halfPlaneCutoffCompletedDerivative, ite_true, Bool.false_eq_true, ite_false, m]

end PLaplaceGenus

#print axioms PLaplaceGenus.halfPlaneDualEnergyDensity_rotated
#print axioms PLaplaceGenus.halfPlaneCutoffStreamFlux_outward_at_zero_unchanged
#print axioms PLaplaceGenus.halfPlaneCutoffStreamFlux_energy_tendsto
