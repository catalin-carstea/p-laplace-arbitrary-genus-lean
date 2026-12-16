import TauCeti.Analysis.Sobolev.Translation
import TauCeti.Analysis.Sobolev.W1p.Density

open Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Whole-space scalar W¹,² controls the norm of every quotient in a
unit direction by the norm of its weak gradient. -/
theorem eLpNorm_scaled_shift_W12_le
    (u : W1p μ ⊤ 2) {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : t ≠ 0) :
    eLpNorm (fun x => t⁻¹ * (W1p.value u (x + t • v) - W1p.value u x)) 2 μ ≤
      ‖W1p.gradient u‖ₑ := by
  let h := t • v
  have hQ := W1p.eLpNorm_value_comp_add_sub_value_le_mul_enorm_gradient h
    (W1p.mem_w1p0Submodule_top (by simp) u)
  change eLpNorm (t⁻¹ • fun x => W1p.value u (x + h) - W1p.value u x) 2 μ ≤ _
  rw [eLpNorm_const_smul]
  have hn : ‖h‖ₑ = ‖t‖ₑ := by
    rw [← ofReal_norm, norm_smul, hv, mul_one, ofReal_norm]
  calc
    _ ≤ ‖t⁻¹‖ₑ * (‖h‖ₑ * ‖W1p.gradient u‖ₑ) := by gcongr
    _ = _ := by rw [hn, ← mul_assoc, ← eNorm_mul, inv_mul_cancel₀ ht, eNorm_one, one_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.eLpNorm_scaled_shift_W12_le
