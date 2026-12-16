import Proof.WolffAdaptedInverseJacobian
import Proof.WolffInverseChartSecondDerivative

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A uniform forward Jacobian gap, entry bound and scaled second
derivative bound supply both inverse-chart estimates used by the
residual and principal coefficient callers. -/
theorem inverseChart_scaledJets_le
    {f g : E → E} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g V)
    (hgf : EqOn (g ∘ f) id U) (hfg : EqOn (f ∘ g) id V)
    (hmap : MapsTo g V U) {x : E} (hx : x ∈ V)
    {h a M D : ℝ} (hh : 0 < h) (ha : 0 < a) (hM : 0 ≤ M)
    (hP : ∀ i j, |euclideanJacobian (fderiv ℝ f (g x)) i j| ≤ M)
    (hdet : a ≤ |(euclideanJacobian (fderiv ℝ f (g x))).det|)
    (hD : h * ‖iteratedFDeriv ℝ 2 f (g x)‖ ≤ D) :
    ‖iteratedFDeriv ℝ 1 g x‖ ≤ 4 * (M/a) ∧
      h * ‖iteratedFDeriv ℝ 2 g x‖ ≤ D * (4 * (M/a))^3 := by
  have hw : f (g x) = x := hfg hx
  have hfAt := (hf.contDiffAt (hU.mem_nhds (hmap hx))).differentiableAt (by norm_num)
  have hgAt := (hg.contDiffAt (hV.mem_nhds hx)).differentiableAt (by norm_num)
  have hEq := (Filter.eventuallyEq_of_mem (hU.mem_nhds (hmap hx)) hgf).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (g x) (hw.symm ▸ hgAt) hfAt, fderiv_id, hw] at hEq
  have hB : ‖fderiv ℝ g x‖ ≤ 4*(M/a) :=
    norm_inverseLinearMap_le_of_jacobian hEq hM hP ha hdet
  refine ⟨by simpa only [norm_iteratedFDeriv_one] using hB,?_⟩
  have hs := norm_iteratedFDeriv_two_inverseChart_le hU hV hf hg hgf hfg hmap hx
  calc
    _ ≤ h * (‖iteratedFDeriv ℝ 2 f (g x)‖ * ‖fderiv ℝ g x‖^3) :=
      mul_le_mul_of_nonneg_left hs hh.le
    _ = (h * ‖iteratedFDeriv ℝ 2 f (g x)‖) * ‖fderiv ℝ g x‖^3 := by ring
    _ ≤ _ := mul_le_mul hD (pow_le_pow_left₀ (norm_nonneg _) hB 3) (pow_nonneg (norm_nonneg _) _) (by
      exact (mul_nonneg hh.le (norm_nonneg _)).trans hD)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.inverseChart_scaledJets_le
