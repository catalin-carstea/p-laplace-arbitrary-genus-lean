import TauPlanarCordes
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.Frobenius

noncomputable section

namespace PLaplaceGenus
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- Absorb a measurable Cordes error in the exact Hessian energy norm.
The matrix field is allowed to vary measurably in the independent variable. -/
theorem planarCordes_measurable_absorption
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {H : X → Mat₂} {T F : X → ℝ} {A : X → Mat₂} {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hH : MemLp H 2 μ) (hF : MemLp F 2 μ) (hT : MemLp T 2 μ)
    (hEq : eLpNorm H 2 μ = eLpNorm T 2 μ)
    (herr : ∀ᵐ x ∂μ, ‖A x‖ ≤ q ∧ T x - F x = ∑ i, ∑ j, A x i j * H x i j) :
    (eLpNorm H 2 μ).toReal ≤ (eLpNorm F 2 μ).toReal / (1 - q) := by
  have hP : ∀ᵐ x ∂μ, ‖T x‖ ≤ ‖F x‖ + q * ‖H x‖ := by
    filter_upwards [herr] with x hx
    have he : |T x - F x| ≤ q * ‖H x‖ := by
      rw [hx.2]
      exact (abs_planar_hessian_pairing_le (A x) (H x)).trans (mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _))
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have ht := abs_add_le (F x) (T x - F x)
    rw [add_comm, sub_add_cancel] at ht
    exact ht.trans (add_le_add (le_refl _) he)
  have hNorm : eLpNorm T 2 μ ≤ eLpNorm F 2 μ + ENNReal.ofReal q * eLpNorm H 2 μ := by
    calc
      _ ≤ eLpNorm (fun x => ‖F x‖ + q * ‖H x‖) 2 μ :=
        eLpNorm_mono_ae_real hT.aestronglyMeasurable hP
      _ ≤ eLpNorm (fun x => ‖F x‖) 2 μ + eLpNorm (fun x => q * ‖H x‖) 2 μ :=
        eLpNorm_add_le (f := fun x => ‖F x‖) (g := fun x => q * ‖H x‖) (by norm_num)
      _ = _ := by
        change eLpNorm (fun x => ‖F x‖) 2 μ + eLpNorm (q • fun x => ‖H x‖) 2 μ = _
        rw [eLpNorm_const_smul, eLpNorm_norm F hF.aestronglyMeasurable,
          eLpNorm_norm H hH.aestronglyMeasurable, ← ofReal_norm, Real.norm_of_nonneg hq]; rfl
  rw [← hEq] at hNorm
  have hqTop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hF.eLpNorm_ne_top, ENNReal.mul_ne_top hqTop hH.eLpNorm_ne_top⟩) hNorm
  rw [ENNReal.toReal_add hF.eLpNorm_ne_top (ENNReal.mul_ne_top hqTop hH.eLpNorm_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hq] at hR
  apply (le_div_iff₀ (sub_pos.mpr hq₁)).2
  linarith only [hR]

end PLaplaceGenus

#print axioms PLaplaceGenus.planarCordes_measurable_absorption
