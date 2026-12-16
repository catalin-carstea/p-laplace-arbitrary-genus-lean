import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Metric Set

namespace PLaplaceGenus.Wolff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The closed-ball contraction with the semiclassical losses included in
the normalized residual and right-inverse bounds. -/
theorem exists_correction_fixedPoint_of_bound
    (R : F →L[ℝ] E) (N : E → F) (err : F)
    {h δ C_R C_E C_N : ℝ} (hh : 0 < h) (hhδ : h ^ 2 ≤ δ)
    (hR₀ : 0 ≤ C_R) (hN₀ : 0 ≤ C_N)
    (hRnorm : ∀ f, ‖R f‖ ≤ (C_R / h) * ‖f‖)
    (hErr : ‖err‖ ≤ C_E * h ^ 4) (hNzero : N 0 = 0)
    (hN : ∀ r v : E, ‖r‖ ≤ δ → ‖v‖ ≤ δ →
      ‖N r - N v‖ ≤ C_N * (‖r‖ + ‖v‖) * ‖r - v‖)
    (hself : C_R * (C_E + C_N) * h ≤ 1) (hcontr : 2 * C_R * C_N * h < 1) :
    ∃ r : E, ‖r‖ ≤ h ^ 2 ∧ ‖r‖ ≤ C_R * (C_E + C_N) * h ^ 3 ∧
      -R (err + N r) = r := by
  let A (r : E) := -R (err + N r)
  let S := closedBall (0 : E) (h ^ 2)
  have hzero : (0 : E) ∈ S := mem_closedBall_self (sq_nonneg h)
  have hmem {r : E} : r ∈ S ↔ ‖r‖ ≤ h ^ 2 := by simp [S, mem_closedBall, dist_eq_norm]
  have hre (r : E) (hr : r ∈ S) : ‖A r‖ ≤ C_R * (C_E + C_N) * h ^ 3 := by
    have hnr := hmem.mp hr
    have hz := hN r 0 (hnr.trans hhδ) ((hmem.mp hzero).trans hhδ)
    simp only [hNzero, sub_zero, norm_zero, add_zero] at hz
    have hnr' : ‖N r‖ ≤ C_N * h ^ 4 := hz.trans (by
      calc
        _ ≤ C_N * (h ^ 2) * (h ^ 2) := by gcongr
        _ = _ := by ring)
    calc
      ‖A r‖ ≤ (C_R / h) * ‖err + N r‖ := by
        rw [show ‖A r‖ = ‖R (err + N r)‖ by exact norm_neg _]
        exact hRnorm _
      _ ≤ (C_R / h) * ((C_E + C_N) * h ^ 4) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (by positivity)
      _ = _ := by field_simp
  have hmaps : MapsTo A S S := by
    intro r hr
    apply hmem.mpr
    calc
      ‖A r‖ ≤ C_R * (C_E + C_N) * h ^ 3 := hre r hr
      _ = (C_R * (C_E + C_N) * h) * h ^ 2 := by ring
      _ ≤ h ^ 2 := by simpa using mul_le_mul_of_nonneg_right hself (sq_nonneg h)
  let K : NNReal := ⟨2 * C_R * C_N * h, by positivity⟩
  have hA : ContractingWith K (hmaps.restrict A S S) := by
    refine ⟨hcontr, LipschitzWith.of_dist_le_mul ?_⟩
    intro r v
    change dist (A r.1) (A v.1) ≤ (2 * C_R * C_N * h) * dist r.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    have heq : A r.1 - A v.1 = -R (N r.1 - N v.1) := by
      simp only [A, map_sub, map_add]
      abel
    rw [heq, norm_neg]
    have hv := hN r.1 v.1 ((hmem.mp r.2).trans hhδ) ((hmem.mp v.2).trans hhδ)
    calc
      ‖R (N r.1 - N v.1)‖ ≤ (C_R / h) * ‖N r.1 - N v.1‖ :=
        hRnorm _
      _ ≤ (C_R / h) * (C_N * (h ^ 2 + h ^ 2) * ‖r.1 - v.1‖) := by
        apply mul_le_mul_of_nonneg_left (hv.trans ?_) (by positivity)
        gcongr
        exacts [hmem.mp r.2, hmem.mp v.2]
      _ = _ := by field_simp; ring
  obtain ⟨r, hr, hfix, -, -⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hA hzero (edist_ne_top _ _)
  change A r = r at hfix
  exact ⟨r, hmem.mp hr, hfix ▸ hre r hr, hfix⟩

/-- The corrected equation when the right inverse is given for an operator
with values in the forcing space. -/
theorem exists_correction_fixedPoint
    (L : E →L[ℝ] F) (R : F →L[ℝ] E) (N : E → F) (err : F)
    {h δ C_R C_E C_N : ℝ} (hh : 0 < h) (hhδ : h ^ 2 ≤ δ)
    (hR₀ : 0 ≤ C_R) (hN₀ : 0 ≤ C_N)
    (hR : ∀ f, L (R f) = f) (hRnorm : ‖R‖ ≤ C_R / h)
    (hErr : ‖err‖ ≤ C_E * h ^ 4) (hNzero : N 0 = 0)
    (hN : ∀ r v : E, ‖r‖ ≤ δ → ‖v‖ ≤ δ →
      ‖N r - N v‖ ≤ C_N * (‖r‖ + ‖v‖) * ‖r - v‖)
    (hself : C_R * (C_E + C_N) * h ≤ 1) (hcontr : 2 * C_R * C_N * h < 1) :
    ∃ r : E, ‖r‖ ≤ h ^ 2 ∧ ‖r‖ ≤ C_R * (C_E + C_N) * h ^ 3 ∧
      L r + err + N r = 0 := by
  obtain ⟨r, hr, hr', hfix⟩ := exists_correction_fixedPoint_of_bound R N err hh hhδ
    hR₀ hN₀ (fun f => (R.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hRnorm (norm_nonneg _))) hErr hNzero hN hself hcontr
  refine ⟨r, hr, hr', ?_⟩
  have hEq := congrArg L hfix
  simp only [map_neg, hR] at hEq
  rw [← hEq]
  abel

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_correction_fixedPoint

#print axioms PLaplaceGenus.Wolff.exists_correction_fixedPoint_of_bound
