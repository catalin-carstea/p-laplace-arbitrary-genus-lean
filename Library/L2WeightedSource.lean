import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

/-- The L² source estimate for a weighted local equation from its
pointwise decomposition into two variable terms and a fixed forcing. -/
theorem memLp_and_norm_le_of_weighted_source {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F G U L : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : AEStronglyMeasurable F μ) (hG : MemLp G 2 μ) (hU : MemLp U 2 μ) (hL : MemLp L 2 μ)
    (h : ∀ᵐ x ∂μ, ‖F x‖ ≤ C * (‖G x‖ + ‖U x‖) + ‖L x‖) :
    MemLp F 2 μ ∧ (eLpNorm F 2 μ).toReal ≤
      C * ((eLpNorm G 2 μ).toReal + (eLpNorm U 2 μ).toReal) + (eLpNorm L 2 μ).toReal := by
  let P := fun x => C * (‖G x‖ + ‖U x‖) + ‖L x‖
  have hP : MemLp P 2 μ := ((hG.norm.add hU.norm).const_mul C).add hL.norm
  refine ⟨hP.of_le hF (h.mono fun x hx => hx.trans (le_abs_self _)), ?_⟩
  let g₀ := eLpNorm G 2 μ
  let u₀ := eLpNorm U 2 μ
  let l₀ := eLpNorm L 2 μ
  have hg₀ : g₀ ≠ ∞ := hG.eLpNorm_ne_top
  have hu₀ : u₀ ≠ ∞ := hU.eLpNorm_ne_top
  have hl₀ : l₀ ≠ ∞ := hL.eLpNorm_ne_top
  have hCP : ENNReal.ofReal C * (g₀ + u₀) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hg₀, hu₀⟩)
  let G' := fun x => ‖G x‖
  let U' := fun x => ‖U x‖
  let L' := fun x => ‖L x‖
  have hFold : P = C • (G' + U') + L' := by funext x; exact rfl
  have hSub : eLpNorm (G' + U') 2 μ ≤ g₀ + u₀ := by
    exact (eLpNorm_add_le (f := G') (g := U') (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq (by
      change eLpNorm (fun x => ‖G x‖) 2 μ + eLpNorm (fun x => ‖U x‖) 2 μ = _
      rw [eLpNorm_norm G hG.aestronglyMeasurable, eLpNorm_norm U hU.aestronglyMeasurable])
  have hScale : eLpNorm (C • (G' + U')) 2 μ ≤ ENNReal.ofReal C * (g₀ + u₀) := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC]
    simpa only [mul_comm (ENNReal.ofReal C)] using mul_le_mul_left hSub (ENNReal.ofReal C)
  have hTotal : eLpNorm F 2 μ ≤ ENNReal.ofReal C * (g₀ + u₀) + l₀ := by
    calc
      _ ≤ eLpNorm P 2 μ := eLpNorm_mono_ae_real hF h
      _ ≤ eLpNorm (C • (G' + U')) 2 μ + eLpNorm L' 2 μ := by
        rw [hFold]
        exact eLpNorm_add_le (by norm_num)
      _ ≤ _ := add_le_add hScale (by rw [show L' = fun x => ‖L x‖ from rfl,
        eLpNorm_norm L hL.aestronglyMeasurable])
  have hx := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hCP, hl₀⟩) hTotal
  rw [ENNReal.toReal_add hCP hl₀, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_add hg₀ hu₀] at hx
  exact hx

end PLaplaceGenus

#print axioms PLaplaceGenus.memLp_and_norm_le_of_weighted_source
