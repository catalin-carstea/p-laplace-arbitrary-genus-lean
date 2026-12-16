import DirichletLowerExponent
import TauCeti.Analysis.Sobolev.Embedding

open MeasureTheory TauCeti TopologicalSpace Set
open scoped ENNReal NNReal

noncomputable section

namespace PLaplaceGenus

set_option maxHeartbeats 2300000 in
/-- On a bounded planar patch the lower gradient exponent still bounds the
square-integrable value of an actual homogeneous Dirichlet jet. -/
theorem exists_planar_dirichlet_L2_control
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hd : Module.finrank ℝ E = 2) {U : Opens E} [IsFiniteMeasure (μ.restrict (U : Set E))]
    (hU : Bornology.IsBounded (U : Set E)) {p : ℝ} (h₁ : 1 < p) (h₂ : p < 2)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hpq : ENNReal.ofReal p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p μ U 2, u ∈ w1p0Submodule μ U 2 →
      ‖W1p.value u‖ ≤ C * ‖W1p.gradient (W1p.ofExponentLEL hpq u)‖ := by
  let P := ENNReal.ofReal p
  let C := eLpNormLESNormFDerivOfLeConst ℝ μ (U : Set E) P.toNNReal (2 : ℝ≥0)
  have hpd : P < (Module.finrank ℝ E : ℝ≥0∞) := by
    rw [hd]
    change ENNReal.ofReal p < (2 : ℝ≥0∞)
    rw [← ENNReal.ofReal_ofNat 2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).2 h₂
  have hExp : P.toReal⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹ ≤ ((2 : ℝ≥0) : ℝ)⁻¹ := by
    rw [hd, show P.toReal = p by exact ENNReal.toReal_ofReal (by linarith)]
    norm_num
    have hi : p⁻¹ ≤ 1 := (inv_le_one₀ (by linarith : 0 < p)).2 h₁.le
    linarith
  refine ⟨C, C.coe_nonneg, fun u hu => ?_⟩
  let w := W1p.ofExponentLEL hpq u
  have hw : w ∈ w1p0Submodule μ U P := W1p.ofExponentLEL_mem_w1p0Submodule hpq hu
  have h := W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded hpd hExp hU hw
  change eLpNorm (W1p.value w : E → ℝ) 2 _ ≤ (C : ℝ≥0∞) * ‖W1p.gradient w‖ₑ at h
  dsimp only [w] at h
  change eLpNorm (W1p.value (W1p.ofExponentLE hpq u) : E → ℝ) 2 _ ≤ _ at h
  rw [eLpNorm_congr_ae ((Filter.EventuallyEq.of_eq (W1p.coeFn_value_ofExponentLE hpq u))), ← Lp.eNorm_def] at h
  have hr := ENNReal.toReal_mono (by finiteness) h
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using hr

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_planar_dirichlet_L2_control
