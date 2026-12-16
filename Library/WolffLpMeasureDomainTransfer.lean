import WolffLpMeasureDomination

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal

namespace PLaplaceGenus.Wolff

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- The dominated representative identity after restricting both measures
to the same physical region. -/
def lpMeasureDominationRestrictL {C : ℝ} (hC : 0 ≤ C)
    (hν : ν ≤ ENNReal.ofReal C • μ) (D : Set X) :
    Lp ℝ 2 (μ.restrict D) →L[ℝ] Lp ℝ 2 (ν.restrict D) :=
  lpMeasureDominationL hC (by rw [← Measure.restrict_smul]; exact Measure.restrict_mono_measure hν D)

theorem lpMeasureDominationRestrictL_apply_ae {C : ℝ} (hC : 0 ≤ C)
    (hν : ν ≤ ENNReal.ofReal C • μ) (D : Set X) (u : Lp ℝ 2 (μ.restrict D)) :
    (lpMeasureDominationRestrictL hC hν D u : X → ℝ) =ᵐ[ν.restrict D] u :=
  lpMeasureDominationL_apply_ae hC _ u

theorem lpMeasureDominationRestrictL_norm_apply_le {C : ℝ} (hC : 0 ≤ C)
    (hν : ν ≤ ENNReal.ofReal C • μ) (D : Set X) (u : Lp ℝ 2 (μ.restrict D)) :
    ‖lpMeasureDominationRestrictL hC hν D u‖ ≤ Real.sqrt C * ‖u‖ :=
  lpMeasureDominationL_norm_apply_le hC _ u

/-- Restriction after changing measure recovers the original value whenever
the extension had that restriction before changing back. -/
theorem lpMeasureDominationRestrictL_preserves_extension
    {D₁ D : Set X} (hD : D₁ ⊆ D) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hν : ν ≤ ENNReal.ofReal C₁ • μ) (hμ : μ ≤ ENNReal.ofReal C₂ • ν)
    (f : Lp ℝ 2 (ν.restrict D₁)) (u : Lp ℝ 2 (μ.restrict D))
    (hu : lpMeasureRestrictionL (Measure.restrict_mono_set μ hD) u =
      lpMeasureDominationRestrictL hC₂ hμ D₁ f) :
    lpMeasureRestrictionL (Measure.restrict_mono_set ν hD)
      (lpMeasureDominationRestrictL hC₁ hν D u) = f := by
  have h₁ := lpMeasureRestrictionL_apply_ae (Measure.restrict_mono_set μ hD) u
  rw [hu] at h₁
  have hν₁ : ν.restrict D₁ ≤ ENNReal.ofReal C₁ • μ.restrict D₁ := by
    rw [← Measure.restrict_smul]
    exact Measure.restrict_mono_measure hν D₁
  have h₁' := (Measure.absolutelyContinuous_of_le_smul hν₁).ae_le
    (h₁.symm.trans (lpMeasureDominationRestrictL_apply_ae hC₂ hμ D₁ f))
  have h₂ := (lpMeasureDominationRestrictL_apply_ae hC₁ hν D u).filter_mono
    (ae_mono (Measure.restrict_mono_set ν hD))
  apply Lp.ext
  exact (lpMeasureRestrictionL_apply_ae (Measure.restrict_mono_set ν hD)
    (lpMeasureDominationRestrictL hC₁ hν D u)).trans (h₂.trans h₁')

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.lpMeasureDominationRestrictL_preserves_extension
