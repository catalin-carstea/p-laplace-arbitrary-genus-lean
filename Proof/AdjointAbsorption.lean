import Proof.HilbertAdjointRightInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PLaplaceGenus

/-- Combining the scaled H² estimate with the Carleman zeroth-order bound
gives the precise small coefficient h + L⁻¹/². -/
theorem adjoint_scaled_error_bound (h L C₀ C₂ Cₑ v q w e : ℝ)
    (hh : 0 < h) (hL : 0 < L) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hCₑ : 0 ≤ Cₑ)
    (hq : 0 ≤ q)
    (hzero : v ≤ C₀ * h / Real.sqrt L * q)
    (hH2 : w ≤ C₂ * (h ^ 2 * q + v))
    (herr : e ≤ Cₑ / h * w) :
    e ≤ (Cₑ * C₂ * (1 + C₀)) * (h + (Real.sqrt L)⁻¹) * q := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hsecond := mul_le_mul_of_nonneg_left hH2 (div_nonneg hCₑ hh.le)
  have hp' : e ≤ Cₑ / h * C₂ * (h ^ 2 * q + C₀ * h / Real.sqrt L * q) := by
    have hh2 : C₂ * (h ^ 2 * q + v) ≤ C₂ * (h ^ 2 * q + C₀ * h / Real.sqrt L * q) := by gcongr
    have hh3 := mul_le_mul_of_nonneg_left hh2 (div_nonneg hCₑ hh.le)
    nlinarith
  have hterm : Cₑ / h * C₂ * (h ^ 2 * q + C₀ * h / Real.sqrt L * q) =
      Cₑ * C₂ * (h + C₀ * (Real.sqrt L)⁻¹) * q := by
    field_simp
  rw [hterm] at hp'
  have hcmp : h + C₀ * (Real.sqrt L)⁻¹ ≤ (1 + C₀) * (h + (Real.sqrt L)⁻¹) := by
    have hinv : 0 ≤ (Real.sqrt L)⁻¹ := inv_nonneg.mpr hs.le
    nlinarith [mul_nonneg hC₀ hh.le]
  have hmul := mul_le_mul_of_nonneg_left hcmp (mul_nonneg hCₑ hC₂)
  have hmul' := mul_le_mul_of_nonneg_right hmul hq
  nlinarith

/-- Choose L first, then h₀, with an explicit uniform absorption margin. -/
theorem choose_adjoint_absorption_parameters (K : ℝ) (hK : 0 ≤ K) :
    ∃ L h₀ : ℝ, 1 ≤ L ∧ 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → K * (h + (Real.sqrt L)⁻¹) ≤ 1 / 4 := by
  let B := 8 * K + 1
  have hB : 0 < B := by dsimp [B]; linarith
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  refine ⟨B ^ 2, B⁻¹, ?_, inv_pos.mpr hB, fun h hh hsmall => ?_⟩
  · nlinarith
  · have hsqrt : Real.sqrt (B ^ 2) = B := by rw [Real.sqrt_sq_eq_abs, abs_of_pos hB]
    rw [hsqrt]
    have hr : K / B ≤ 1 / 8 := by
      apply (div_le_iff₀ hB).2
      dsimp [B]
      nlinarith
    have hh' : K * h ≤ K * B⁻¹ := mul_le_mul_of_nonneg_left hsmall.le hK
    have heq : K * B⁻¹ = K / B := by ring
    rw [heq] at hh'
    nlinarith

/-- Abstract absorption of the conjugated perturbation, with L fixed before h. -/
theorem adjoint_absorb_conjugated {D H : Type*} [NormedAddCommGroup H]
    (j : D → H) (Q E : ℝ → ℝ → D → H) (W : ℝ → ℝ → D → ℝ)
    (δ : ℝ → ℝ) (C₀ C₂ Cₑ : ℝ) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hCₑ : 0 ≤ Cₑ)
    (hδ : ∀ L, 1 ≤ L → 0 < δ L)
    (hzero : ∀ L h v, 1 ≤ L → 0 < h → h < δ L →
      ‖j v‖ ≤ C₀ * h / Real.sqrt L * ‖Q L h v‖)
    (hH2 : ∀ L h v, 1 ≤ L → 0 < h → h < δ L →
      W L h v ≤ C₂ * (h ^ 2 * ‖Q L h v‖ + ‖j v‖))
    (herr : ∀ L h v, 1 ≤ L → 0 < h → h < δ L →
      ‖E L h v‖ ≤ Cₑ / h * W L h v) :
    ∃ L h₀ : ℝ, 1 ≤ L ∧ 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ → ∀ v,
      ‖j v‖ ≤ (2 * C₀) * h * ‖Q L h v + E L h v‖ := by
  let K := Cₑ * C₂ * (1 + C₀)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨L, ε, hL, hε, hsmall⟩ := choose_adjoint_absorption_parameters K hK
  refine ⟨L, min ε (δ L), hL, lt_min hε (hδ L hL), fun h hh hlt v => ?_⟩
  have hε' : h < ε := lt_of_lt_of_le hlt (min_le_left _ _)
  have hδ' : h < δ L := lt_of_lt_of_le hlt (min_le_right _ _)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hsqrt : 1 ≤ Real.sqrt L := by
    have h := Real.sqrt_le_sqrt hL
    simpa only [Real.sqrt_one] using h
  have hsc := adjoint_scaled_error_bound h L C₀ C₂ Cₑ ‖j v‖ ‖Q L h v‖ (W L h v) ‖E L h v‖
    hh hLpos hC₀ hC₂ hCₑ (norm_nonneg _) (hzero L h v hL hh hδ') (hH2 L h v hL hh hδ') (herr L h v hL hh hδ')
  have habs : ‖E L h v‖ ≤ (1 / 4 : ℝ) * ‖Q L h v‖ := by
    apply hsc.trans
    exact mul_le_mul_of_nonneg_right (hsmall h hh hε') (norm_nonneg _)
  have htri : ‖Q L h v‖ ≤ ‖Q L h v + E L h v‖ + ‖E L h v‖ := by
    have h := norm_sub_le (Q L h v + E L h v) (E L h v)
    simpa only [add_sub_cancel_right] using h
  have hq : ‖Q L h v‖ ≤ 2 * ‖Q L h v + E L h v‖ := by nlinarith [norm_nonneg (Q L h v + E L h v)]
  have hbound : C₀ * h / Real.sqrt L ≤ C₀ * h := div_le_self (mul_nonneg hC₀ hh.le) hsqrt
  have hbase := (hzero L h v hL hh hδ').trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hq (mul_nonneg hC₀ hh.le)
  nlinarith

/-- Remove a bounded exponential-type conjugation from an absorbed estimate. -/
theorem adjoint_unconjugate {D H : Type*} [NormedAddCommGroup H]
    (j : D → H) (Q E : ℝ → ℝ → D → H) (W : ℝ → ℝ → D → ℝ)
    (δ : ℝ → ℝ) (C₀ C₂ Cₑ : ℝ) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hCₑ : 0 ≤ Cₑ)
    (hδ : ∀ L, 1 ≤ L → 0 < δ L)
    (hzero : ∀ L h v, 1 ≤ L → 0 < h → h < δ L → ‖j v‖ ≤ C₀ * h / Real.sqrt L * ‖Q L h v‖)
    (hH2 : ∀ L h v, 1 ≤ L → 0 < h → h < δ L → W L h v ≤ C₂ * (h ^ 2 * ‖Q L h v‖ + ‖j v‖))
    (herr : ∀ L h v, 1 ≤ L → 0 < h → h < δ L → ‖E L h v‖ ≤ Cₑ / h * W L h v)
    (U : ℝ → D → D) (V : ℝ → H → H) (A : ℝ → D → H) (M : ℝ → ℝ)
    (hM : ∀ L, 1 ≤ L → 0 ≤ M L)
    (hbelow : ∀ L v, 1 ≤ L → ‖j v‖ ≤ ‖j (U L v)‖)
    (habove : ∀ L z, 1 ≤ L → ‖V L z‖ ≤ M L * ‖z‖)
    (hconj : ∀ L h v, 1 ≤ L → 0 < h → h < δ L →
      Q L h (U L v) + E L h (U L v) = V L (A h v)) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ → ∀ v,
      ‖j v‖ ≤ C * h * ‖A h v‖ := by
  obtain ⟨L, ε, hL, hε, habs⟩ := adjoint_absorb_conjugated j Q E W δ C₀ C₂ Cₑ hC₀ hC₂ hCₑ hδ hzero hH2 herr
  let h₀ := min ε (δ L)
  have hML : 0 ≤ M L := hM L hL
  refine ⟨2 * C₀ * M L, h₀, by positivity, lt_min hε (hδ L hL), fun h hh hlt v => ?_⟩
  have hhε : h < ε := lt_of_lt_of_le hlt (min_le_left _ _)
  have hhδ : h < δ L := lt_of_lt_of_le hlt (min_le_right _ _)
  calc
    ‖j v‖ ≤ ‖j (U L v)‖ := hbelow L v hL
    _ ≤ (2 * C₀) * h * ‖Q L h (U L v) + E L h (U L v)‖ := habs h hh hhε (U L v)
    _ = (2 * C₀) * h * ‖V L (A h v)‖ := by rw [hconj L h v hL hh hhδ]
    _ ≤ (2 * C₀) * h * (M L * ‖A h v‖) := mul_le_mul_of_nonneg_left (habove L _ hL) (by positivity)
    _ = (2 * C₀ * M L) * h * ‖A h v‖ := by ring

/-- Downstream distributional caller: every small-h adjoint estimate yields a
normalized Hilbert-space right inverse with the exact O(h) norm. -/
theorem adjoint_estimate_yields_right_inverse {D H : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (j : D →ₗ[ℝ] H) (A : ℝ → D →ₗ[ℝ] H) (C h₀ : ℝ) (hC : 0 ≤ C)
    (hest : ∀ h, 0 < h → h < h₀ → ∀ v, ‖j v‖ ≤ C * h * ‖A h v‖) :
    ∀ h, 0 < h → h < h₀ → ∃ R : H →L[ℝ] H, ‖R‖ ≤ C * h ∧
      (∀ F v, inner ℝ (R F) (A h v) = inner ℝ F (j v)) ∧
      (∀ F, R F ∈ (A h).range.topologicalClosure) := by
  intro h hh hsmall
  exact hilbert_adjoint_right_inverse j (A h) (C * h) (mul_nonneg hC hh.le) (hest h hh hsmall)

#print axioms adjoint_estimate_yields_right_inverse
#print axioms adjoint_unconjugate
#print axioms adjoint_absorb_conjugated
#print axioms choose_adjoint_absorption_parameters
#print axioms adjoint_scaled_error_bound
end PLaplaceGenus
