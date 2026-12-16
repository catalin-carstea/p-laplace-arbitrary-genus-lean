import WolffGlobalNonlinearRemainder
import WolffRemainderFiniteModelMultipliers

noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory Filter Function Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff BigOperators


namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform normalized global bound on a planar physical weak graph. The
constant depends on the fixed model shapes and the common bounds, even
when the number of affine patches changes with wavelength. -/
theorem exists_uniform_normalized_wolff_remainder_of_finite_models
    {σ : Type*} [Fintype σ] (model : σ → Opens E)
    (hcompact : ∀ i, IsCompact (closure (model i : Set E)))
    (hmul : ∀ i, HasH3Mul (model i)) (p A H : ℝ) (hH : 0 ≤ H) (N : ℕ)
    (hrad : ∀ i, H3RadialVectorEstimate (model i) (EuclideanSpace.basisFun (Fin 2) ℝ) p A) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ {ι : Type*} [Fintype ι] {Ω : Opens E} {h : ℝ}, 0 < h →
      ∀ (Q : WolffAffineRemainderCover Ω h ι) (shape : ι → σ),
      (∀ i, Q.rescaled i = model (shape i)) → Q.overlap ≤ N →
      ∀ (a : E → E) (c P G : (Fin 2 × Fin 2) → E → ℝ) (q : E → ℝ),
      WolffRescaledCoefficientJets Q c P G q H →
      (∀ i, ChartRadialBackground (Q.rescaled i) (a ∘ affineDilation (Q.center i) h) A) →
      ∀ r s : ChartH Ω 4, normalizedChartNorm h 4 r ≤ ε → normalizedChartNorm h 4 s ≤ ε →
      ∃ w : ChartVector Ω 3, ∃ v : ChartH Ω 2,
        (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
          physicalWeightedFluxDifference h p a c P G r s j) ∧
        (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
          physicalAfterFlux h p c q w ∧
        normalizedChartNorm h 2 v ≤ K * (normalizedChartNorm h 4 r + normalizedChartNorm h 4 s) *
          normalizedChartNorm h 4 (r - s) := by
  obtain ⟨A₃, A₂, hA₃, hA₂, hcoef⟩ := exists_chart_coefficients_of_rescaled_jets
    model hcompact hmul H hH
  obtain ⟨δ, C, hδ, hC, hrad'⟩ := exists_radial_bound_of_finite_models model p A hrad
  let S := 2 * A₃ * (1 + 2 * A₃)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let d := δ / (S + 1)
  have hd : 0 < d := div_pos hδ (by linarith)
  let ε := d / (Real.sqrt (N : ℝ) + 1)
  have hε : 0 < ε := div_pos hd (by positivity)
  let K := Real.sqrt (N : ℝ) * (A₂ * (|p - 1| + 4 * A₂)) *
    Real.sqrt 2 * (N : ℝ) * (2 * A₃ * C * S ^ 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨ε, K, hε, hK, ?_⟩
  intro ι _ Ω h hh Q shape hshape hN a c P G q hjet ha r s hr hs
  obtain ⟨M⟩ := hcoef Q shape hshape c P G q hjet
  have hQ : (Q.overlap : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrt : Real.sqrt (Q.overlap : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hQ
  have hsmall (u : ChartH Ω 4) (hu : normalizedChartNorm h 4 u ≤ ε) :
      Real.sqrt (Q.overlap : ℝ) * normalizedChartNorm h 4 u ≤ d := by
    have hn := normalizedChartNorm_nonneg hh 4 u
    refine (mul_le_mul_of_nonneg_right hsqrt hn).trans ?_
    have he := (le_div_iff₀ (by positivity : 0 < Real.sqrt (N : ℝ) + 1)).1 hu
    rw [mul_add, mul_one, mul_comm (normalizedChartNorm h 4 u)] at he
    exact (le_add_of_nonneg_right hn).trans he
  have hbound (i : ι) : ChartRadialBound (Q.rescaled i) p A δ C := by
    rw [hshape i]
    exact hrad' (shape i)
  obtain ⟨w, v, hw, hv, hn⟩ := exists_global_normalized_wolff_remainder hh Q p A a c P G q
    hA₃ hA₃ hA₃ hA₂ hA₂ hC M hbound ha r s (hsmall r hr) (hsmall s hs)
  refine ⟨w, v, hw, hv, hn.trans ?_⟩
  have hr₀ := normalizedChartNorm_nonneg hh 4 r
  have hs₀ := normalizedChartNorm_nonneg hh 4 s
  have hd₀ := normalizedChartNorm_nonneg hh 4 (r - s)
  change (Real.sqrt (Q.overlap : ℝ) * (A₂ * (|p - 1| + 4 * A₂)) *
      Real.sqrt 2 * (Q.overlap : ℝ) * (2 * A₃ * C * S ^ 2)) * _ * _ ≤ K * _ * _
  dsimp [K]
  gcongr

#print axioms exists_uniform_normalized_wolff_remainder_of_finite_models
end PLaplaceGenus.Wolff
