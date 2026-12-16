import NaturalTraceGraphDifferenceBound
import VectorLineDifferenceCriterion
import TauCeti.Analysis.Sobolev.Translation
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace Gradient

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 2500000 in
/-- Integrability and a uniform near-zero L² difference quotient bound
for the graph term, along all unit directions. -/
theorem memLp_naturalTraceGraph_and_uniform_diffquot
    {s : ℝ} (hs : 0 ≤ s) (n : W1p μ ⊤ 2)
    {B : E → ℝ} (hB : ContDiff ℝ 1 B) (hBc : HasCompactSupport B) :
    let f := fun x => naturalTraceGraph hs (B x) (W1p.value n x)
    MemLp f 2 μ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (v : E), ‖v‖ = 1 → ∀ (t : ℝ), t ≠ 0 → |t| ≤ 1 →
        eLpNorm (fun x => t⁻¹ * (f (x + t • v) - f x)) 2 μ ≤ C := by
  intro f
  let N := (W1p.value n : E → ℝ)
  have hNLp : MemLp N 2 μ := by simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value n)
  obtain ⟨M, hM, hBM, hBgrad⟩ := hB.exists_abs_le_and_norm_gradient_le hBc
  have hBnorm (x : E) : ‖fderiv ℝ B x‖ ≤ M := by simpa only [norm_gradient_eq_norm_fderiv] using hBgrad x
  have hBL (x y : E) : |B y - B x| ≤ M * ‖y - x‖ := by
    rw [← Real.norm_eq_abs]
    exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hB.differentiable one_ne_zero z) (fun z _ => hBnorm z) (mem_univ x) (mem_univ y)
  have hf : MemLp f 2 μ := memLp_naturalTraceGraph_comp hs hNLp hB.continuous hBc
  obtain ⟨R, hR⟩ := hBc.isBounded.subset_closedBall (0 : E)
  let K := closedBall (0 : E) (R + 1)
  have hKc : IsCompact K := isCompact_closedBall _ _
  let W := K.indicator (fun x => 1 + |N x|)
  have hW : MemLp W 2 μ := by
    let _ : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    exact (memLp_indicator_iff_restrict hKc.measurableSet.nullMeasurableSet).2
      ((memLp_const (1 : ℝ)).add (by simpa only [Real.norm_eq_abs] using (hNLp.norm.restrict K)))
  let A := (1 + s / 2) * (1 + s) * (2 + 2 * M) ^ s
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let D := A * M
  have hD : 0 ≤ D := mul_nonneg hA hM
  let C := ‖s / 2‖ₑ * ‖W1p.gradient n‖ₑ + ‖D‖ₑ * eLpNorm W 2 μ
  have hCtop : C ≠ (⊤ : ℝ≥0∞) := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top,
      ENNReal.mul_ne_top eNorm_ne_top hW.eLpNorm_ne_top⟩
  have hDiff (v : E) (hv : ‖v‖ = 1) (t : ℝ) (ht : t ≠ 0) (ht₁ : |t| ≤ 1) :
      eLpNorm (fun x => t⁻¹ * (f (x + t • v) - f x)) 2 μ ≤ C := by
    let h := t • v
    let Q := fun x => t⁻¹ * (N (x + h) - N x)
    have hQ₀ := W1p.eLpNorm_value_comp_add_sub_value_le_mul_enorm_gradient h
      (W1p.mem_w1p0Submodule_top (by simp) n)
    have hQ : eLpNorm Q 2 μ ≤ ‖W1p.gradient n‖ₑ := by
      change eLpNorm (t⁻¹ • fun x => N (x + h) - N x) 2 μ ≤ _
      rw [eLpNorm_const_smul]
      have hn : ‖h‖ₑ = ‖t‖ₑ := by rw [← ofReal_norm, norm_smul, hv, mul_one, ofReal_norm]
      calc
        _ ≤ ‖t⁻¹‖ₑ * (‖h‖ₑ * ‖W1p.gradient n‖ₑ) := by gcongr
        _ = _ := by rw [hn, ← mul_assoc, ← eNorm_mul, inv_mul_cancel₀ ht, eNorm_one, one_mul]
    have hQMem : MemLp Q 2 μ :=
      ((hNLp.comp_measurePreserving (measurePreserving_add_right μ h)).sub hNLp).const_mul t⁻¹
    have hFMem : MemLp (fun x => t⁻¹ * (f (x + h) - f x)) 2 μ :=
      ((hf.comp_measurePreserving (measurePreserving_add_right μ h)).sub hf).const_mul t⁻¹
    have hstep (x : E) : |t⁻¹ * (f (x + h) - f x)| ≤ (s / 2) * |Q x| + D * W x :=
      naturalTraceGraph_diffquot_le hs hM hBM hBL hR ht ht₁
        (by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]) x
    calc
      _ ≤ eLpNorm (fun x => (s / 2) * |Q x| + D * W x) 2 μ :=
        eLpNorm_mono_real hFMem.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hstep)
      _ ≤ eLpNorm (fun x => (s / 2) * |Q x|) 2 μ + eLpNorm (fun x => D * W x) 2 μ :=
        eLpNorm_add_le (f := fun x => (s / 2) * |Q x|) (g := fun x => D * W x)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ ≤ C := by
        change eLpNorm ((s / 2) • fun x => |Q x|) 2 μ + eLpNorm (D • W) 2 μ ≤ C
        rw [eLpNorm_const_smul, eLpNorm_const_smul, ← show (fun x => ‖Q x‖) = fun x => |Q x| by
          simp only [Real.norm_eq_abs], eLpNorm_norm Q hQMem.aestronglyMeasurable]
        exact add_le_add (mul_le_mul_right hQ _) le_rfl
  exact ⟨hf, C, hCtop, hDiff⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.memLp_naturalTraceGraph_and_uniform_diffquot
