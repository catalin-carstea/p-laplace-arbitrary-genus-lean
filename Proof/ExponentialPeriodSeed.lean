import Proof.PeriodPhaseCover
import Proof.PeriodAmplitudeAssembly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators

namespace PLaplaceGenus

private def quarterTurnPhase : Fin 4 → ℝ := ![0, Real.pi, Real.pi/2, -Real.pi/2]

private theorem quarterTurnPhase_spans (z : ℂ) :
    ∃ b : Fin 4 → ℝ, (∀ k, 0 ≤ b k) ∧
      (∑ k, (b k : ℂ) * Complex.exp ((quarterTurnPhase k : ℂ) * Complex.I)) = z := by
  let b : Fin 4 → ℝ := ![max z.re 0, max (-z.re) 0, max z.im 0, max (-z.im) 0]
  refine ⟨b, ?_, ?_⟩
  · intro k
    fin_cases k <;> exact le_max_right _ _
  have hre : max z.re 0 - max (-z.re) 0 = z.re := by
    rcases le_total 0 z.re with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  have him : max z.im 0 - max (-z.im) 0 = z.im := by
    rcases le_total 0 z.im with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  calc
    _ = ((max z.re 0 - max (-z.re) 0 : ℝ) : ℂ) +
        ((max z.im 0 - max (-z.im) 0 : ℝ) : ℂ) * Complex.I := by
      conv_lhs => simp [Fin.sum_univ_four, b, quarterTurnPhase, Complex.exp_pi_mul_I,
        Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I]
      rw [Complex.ofReal_sub, Complex.ofReal_sub]
      ring
    _ = z := by rw [hre,him,Complex.re_add_im]

/-- Four separate arcs per period give a continuous logarithmic weight
that realizes all the target periods. In particular, its exponential
is a nonvanishing zero-period seed for analytic approximation. -/
theorem exists_exponential_period_seed_of_exclusive_arcs
    {K ι : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Fintype ι]
    (μ : ι → Measure K) [∀ i, IsFiniteMeasure (μ i)] (D : ι → C(K, ℂ))
    (U : ι × Fin 4 → Set K) (hU : ∀ k, IsOpen (U k))
    (hdisj : Pairwise (fun k l => Disjoint (U k) (U l)))
    (x₀ : ι × Fin 4 → K) (hx : ∀ k, x₀ k ∈ U k)
    (hμ : ∀ k, x₀ k ∈ (μ k.1).support) (hxD : ∀ k, D k.1 (x₀ k) ≠ 0)
    (hsep : ∀ k j, j ≠ k.1 → μ j (U k) = 0) (target : ι → ℂ) :
    ∃ L : C(K, ℂ), ∀ j, (∫ x, Complex.exp (L x) * D j x ∂μ j) = target j := by
  obtain ⟨θ,ρ,hρ,hρx,hρsupp,hphase⟩ := exists_period_phase_cover
    (fun k => D k.1) U hU hdisj x₀ hx hxD (fun k => quarterTurnPhase k.2)
  let angle (x : K) := (θ x : ℂ) * Complex.I
  have hAngle : Continuous angle := (Complex.continuous_ofReal.comp θ.continuous).mul
    continuous_const
  let C (j : ι) : C(K, ℂ) := ⟨fun x => D j x * Complex.exp (angle x),
    (D j).continuous.mul (Complex.continuous_exp.comp hAngle)⟩
  let d (j : ι) : C(K, ℝ) := ⟨fun x => ‖D j x‖,(D j).continuous.norm⟩
  have hNull (k : ι × Fin 4) (j : ι) (hj : j ≠ k.1) : ∀ᵐ x ∂μ j, ρ k x = 0 := by
    have havoid : ∀ᵐ x ∂μ j, x ∉ U k := by
      rw [ae_iff]
      simpa using hsep k j hj
    filter_upwards [havoid] with x hx'
    exact hρsupp k hx'
  have hs (x : K) : Pairwise (fun k l => ρ k x = 0 ∨ ρ l x = 0) := by
    intro k l hkl
    by_cases hx' : x ∈ U k
    · exact Or.inr (hρsupp l (fun hxl => disjoint_left.mp (hdisj hkl) hx' hxl))
    · exact Or.inl (hρsupp k hx')
  obtain ⟨R,hR⟩ := exists_prescribed_periods_of_rayPatches μ C ρ d
    (fun k => Complex.exp ((quarterTurnPhase k : ℂ) * Complex.I)) quarterTurnPhase_spans
    hρ (fun j x => show 0 ≤ ‖D j x‖ from norm_nonneg _) x₀ hμ hρx
    (fun k => show 0 < ‖D k.1 (x₀ k)‖ from norm_pos_iff.mpr (hxD k))
    hphase hNull hs target
  let L : C(K, ℂ) := ⟨fun x => (R x : ℂ) + angle x,
    (Complex.continuous_ofReal.comp R.continuous).add hAngle⟩
  refine ⟨L, fun j => (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (hR j)⟩
  change Complex.exp ((R x : ℂ) + angle x) * D j x =
    (Real.exp (R x) : ℂ) * (D j x * Complex.exp (angle x))
  rw [Complex.exp_add, Complex.ofReal_exp]
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_exponential_period_seed_of_exclusive_arcs
