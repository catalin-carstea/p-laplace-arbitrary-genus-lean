import WolffCorrectedClosedChart

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {Ω V : Opens E} {h : ℝ} {r : ChartH Ω 4}

/-- The exact normalized differential in the original coframe. The
multiplier Pᵀ transforms the adapted gradient to the original coframe. -/
def normalizedCorrectedClosedGradient (J : PhysicalClosedH4Jet V h r) (u₀ : E → ℝ)
    (Ptranspose : closure (V : Set E) → E →L[ℝ] E) (x : closure (V : Set E)) : E :=
  (h * Real.exp (-(x : E) 0 / h)) • Ptranspose x (correctedClosedChartGradient J u₀ x)

theorem continuous_normalizedCorrectedClosedGradient
    (J : PhysicalClosedH4Jet V h r) {u₀ : E → ℝ}
    {Ptranspose : closure (V : Set E) → E →L[ℝ] E}
    (hu₀ : ContinuousOn (gradient u₀) (closure (V : Set E))) (hP : Continuous Ptranspose) :
    Continuous (normalizedCorrectedClosedGradient J u₀ Ptranspose) := by
  have hCoord : Continuous (fun x : closure (V : Set E) => (x : E) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
  have hPhase : Continuous (fun x : closure (V : Set E) => h * Real.exp (-(x : E) 0 / h)) :=
    continuous_const.mul (Real.continuous_exp.comp (hCoord.neg.div_const h))
  exact hPhase.smul (hP.clm_apply (continuous_correctedClosedChartGradient J hu₀))

theorem normalizedCorrectedClosedGradient_eq
    (J : PhysicalClosedH4Jet V h r) (hh : 0 < h)
    (u₀ : E → ℝ) (Ptranspose : closure (V : Set E) → E →L[ℝ] E)
    (a : closure (V : Set E) → E)
    (ha : ∀ x : closure (V : Set E), (h * Real.exp (-(x : E) 0 / h)) • Ptranspose x (gradient u₀ x) = a x)
    (x : closure (V : Set E)) :
    normalizedCorrectedClosedGradient J u₀ Ptranspose x =
      a x + Ptranspose x (J.scaledDisplacement x) := by
  have he : Real.exp (-(x : E) 0 / h) = (Real.exp ((x : E) 0 / h))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  have hs : (h * Real.exp (-(x : E) 0 / h)) * (Real.exp ((x : E) 0 / h) / h) = 1 := by
    rw [he]
    field_simp [hh.ne', Real.exp_ne_zero ((x : E) 0 / h)]
  simp only [normalizedCorrectedClosedGradient, correctedClosedChartGradient, map_add, map_smul,
    smul_add, ha x, smul_smul, hs, one_smul]

/-- The nonvanishing gap holds on the whole closed patch, including its
physical boundary. -/
theorem correctedClosedGradient_nonvanishing
    (J : PhysicalClosedH4Jet V h r) (hh : 0 < h)
    (u₀ : E → ℝ) (Ptranspose : closure (V : Set E) → E →L[ℝ] E)
    (a : closure (V : Set E) → E)
    (ha : ∀ x : closure (V : Set E), (h * Real.exp (-(x : E) 0 / h)) • Ptranspose x (gradient u₀ x) = a x)
    {c C B : ℝ} (hC : 0 ≤ C)
    (haLower : ∀ x, c ≤ ‖a x‖)
    (hP : ∀ x, ‖Ptranspose x‖ ≤ C)
    (hdisp : ∀ x, ‖J.scaledDisplacement x‖ ≤ B)
    (hgap : C * B < c) :
    ∀ x, c - C * B ≤ ‖normalizedCorrectedClosedGradient J u₀ Ptranspose x‖ ∧
      correctedClosedChartGradient J u₀ x ≠ 0 := by
  intro x
  have hb : ‖Ptranspose x (J.scaledDisplacement x)‖ ≤ C * B :=
    ((Ptranspose x).le_opNorm _).trans (mul_le_mul (hP x) (hdisp x) (norm_nonneg _) hC)
  have hTriangle : ‖a x‖ ≤ ‖a x + Ptranspose x (J.scaledDisplacement x)‖ +
      ‖Ptranspose x (J.scaledDisplacement x)‖ := by
    simpa only [add_sub_cancel_right] using
      norm_sub_le (a x + Ptranspose x (J.scaledDisplacement x)) (Ptranspose x (J.scaledDisplacement x))
  have hLower : c - C * B ≤ ‖normalizedCorrectedClosedGradient J u₀ Ptranspose x‖ := by
    rw [normalizedCorrectedClosedGradient_eq J hh u₀ Ptranspose a ha x]
    linarith [haLower x]
  refine ⟨hLower, ?_⟩
  intro hz
  have hzero : normalizedCorrectedClosedGradient J u₀ Ptranspose x = 0 := by
    simp only [normalizedCorrectedClosedGradient, hz, map_zero, smul_zero]
  rw [hzero, norm_zero] at hLower
  linarith

/-- A cubic fixed-point correction bound yields a uniform positive
nonvanishing radius in the wavelength. -/
theorem exists_smallWavelength_closedGradient_gap
    {c C K : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ → C * (K * h ^ 3) < c := by
  have hCK : 0 ≤ C * K := mul_nonneg hC hK
  have hD : 0 < C * K + 1 := by linarith
  let δ := min 1 (c / (C * K + 1))
  refine ⟨δ, lt_min zero_lt_one (div_pos hc hD), ?_⟩
  intro h hh hδ
  have hh₁ : h ≤ 1 := hδ.le.trans (min_le_left _ _)
  have hh₂ : h < c / (C * K + 1) := hδ.trans_le (min_le_right _ _)
  have hpow : h ^ 3 ≤ h := by
    simpa only [pow_succ, pow_zero, one_mul] using
      (mul_le_of_le_one_left hh.le (pow_le_one₀ hh.le hh₁ : h ^ 2 ≤ 1))
  calc
    C * (K * h ^ 3) = (C * K) * h ^ 3 := by ring
    _ ≤ (C * K) * h := mul_le_mul_of_nonneg_left hpow hCK
    _ ≤ (C * K + 1) * h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le
    _ < c := by rw [mul_comm]; exact (lt_div_iff₀ hD).mp hh₂

theorem correctedChartFunction_fderiv_ne_zero
    (J : PhysicalClosedH4Jet V h r) (hV : V ≤ Ω) (hh : 0 < h)
    {u₀ : E → ℝ} (x : E) (hx : x ∈ V) (hu₀ : DifferentiableAt ℝ u₀ x)
    (hN : correctedClosedChartGradient J u₀ ⟨x, subset_closure hx⟩ ≠ 0) :
    fderiv ℝ (correctedChartFunction J u₀) x ≠ 0 := by
  have hd := (correctedChartFunction_hasGradientAt J hV hh x hx hu₀).hasFDerivAt.fderiv
  intro hzero
  exact hN ((toDual ℝ E).injective (hd.symm.trans (hzero.trans (map_zero _).symm)))

#print axioms normalizedCorrectedClosedGradient_eq
#print axioms continuous_normalizedCorrectedClosedGradient
#print axioms correctedClosedGradient_nonvanishing
#print axioms exists_smallWavelength_closedGradient_gap
#print axioms correctedChartFunction_fderiv_ne_zero
end PLaplaceGenus.Wolff
