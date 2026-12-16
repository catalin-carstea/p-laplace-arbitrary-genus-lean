import Proof.WolffInverseOperatorSecondDerivative
import Proof.WolffCompositionJet
import Proof.WolffInverseChartSecondDerivative

noncomputable section

open Function Filter Set ContinuousLinearMap
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The third inverse-chart derivative has a uniform semiclassical
bound from the first two inverse jets and the forward jets. -/
theorem inverseChart_scaledJet_three_le
    {f g : E → E} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ 4 f U) (hg : ContDiffOn ℝ 3 g V)
    (hgf : EqOn (g ∘ f) id U) (hfg : EqOn (f ∘ g) id V)
    (hmap : MapsTo g V U) {x : E} (hx : x ∈ V)
    {h C M : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hg₁ : ‖fderiv ℝ g x‖ ≤ C)
    (hg₂ : h * ‖iteratedFDeriv ℝ 2 g x‖ ≤ C)
    (hf₂ : h * ‖iteratedFDeriv ℝ 2 f (g x)‖ ≤ M)
    (hf₃ : h^2 * ‖iteratedFDeriv ℝ 3 f (g x)‖ ≤ M) :
    h^2 * ‖iteratedFDeriv ℝ 3 g x‖ ≤ M * (3*C^3 + C^4) := by
  let A := fderiv ℝ f ∘ g
  let B := fderiv ℝ g
  have hf' : ContDiffOn ℝ 3 (fderiv ℝ f) U := fun z hz =>
    ((hf.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 3) (by norm_num)).contDiffWithinAt
  have hA : ContDiffOn ℝ 3 A V := hf'.comp hg hmap
  have hB : ContDiffOn ℝ 2 B V := fun z hz =>
    ((hg.contDiffAt (hV.mem_nhds hz)).fderiv_right (m := 2) (by norm_num)).contDiffWithinAt
  have hfd (z : E) (hz : z ∈ U) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  have hgd (z : E) (hz : z ∈ V) : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hV.mem_nhds hz)).differentiableAt (by norm_num)
  have hAB (z : E) (hz : z ∈ V) : A z * B z = 1 := by
    change (fderiv ℝ f (g z)).comp (fderiv ℝ g z) = 1
    rw [← fderiv_comp z (hfd _ (hmap hz)) (hgd _ hz),
      (hfg.eventuallyEq_of_mem (hV.mem_nhds hz)).fderiv_eq, fderiv_id]
    rfl
  have hBA : B x * A x = 1 := by
    have he : f (g x) = x := hfg hx
    have hloc := (hgf.eventuallyEq_of_mem (hU.mem_nhds (hmap hx))).fderiv_eq
      (𝕜 := ℝ)
    rw [fderiv_comp (g x) (he.symm ▸ hgd x hx) (hfd _ (hmap hx)), fderiv_id, he] at hloc
    exact hloc
  have hInv := norm_iteratedFDeriv_two_inverseOperator_le hV hx (hA.of_le (by norm_num)) hB hAB hBA
  have hComp := norm_iteratedFDerivWithin_comp_three hg hf'
    hV.uniqueDiffOn hU.uniqueDiffOn hmap hx
  simp only [iteratedFDerivWithin_of_isOpen _ hV hx,
    iteratedFDerivWithin_of_isOpen _ hU (hmap hx)] at hComp
  have h₁ : ‖fderiv ℝ A x‖ ≤ ‖iteratedFDeriv ℝ 2 f (g x)‖ * ‖fderiv ℝ g x‖ := by
    simpa only [A,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] using hComp.1
  have h₂ : ‖iteratedFDeriv ℝ 2 A x‖ ≤
      ‖iteratedFDeriv ℝ 2 f (g x)‖ * ‖iteratedFDeriv ℝ 2 g x‖ +
        ‖iteratedFDeriv ℝ 3 f (g x)‖ * ‖fderiv ℝ g x‖^2 := by
    simpa only [A,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] using hComp.2.1
  have hA₁ : h * ‖fderiv ℝ A x‖ ≤ M * C := by
    refine (mul_le_mul_of_nonneg_left h₁ hh.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hf₂ hg₁ (norm_nonneg _) hM
  have hA₂ : h^2 * ‖iteratedFDeriv ℝ 2 A x‖ ≤ M*C + M*C^2 := by
    calc
      _ ≤ h^2 * (‖iteratedFDeriv ℝ 2 f (g x)‖ * ‖iteratedFDeriv ℝ 2 g x‖ +
          ‖iteratedFDeriv ℝ 3 f (g x)‖ * ‖fderiv ℝ g x‖^2) :=
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      _ = (h * ‖iteratedFDeriv ℝ 2 f (g x)‖) * (h * ‖iteratedFDeriv ℝ 2 g x‖) +
          (h^2 * ‖iteratedFDeriv ℝ 3 f (g x)‖) * ‖fderiv ℝ g x‖^2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul hf₂ hg₂ (mul_nonneg hh.le (norm_nonneg _)) hM)
        (mul_le_mul hf₃ (pow_le_pow_left₀ (norm_nonneg _) hg₁ 2) (sq_nonneg _) hM)
  have hB₂ : h * ‖fderiv ℝ B x‖ ≤ C := by
    change h * ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ _
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hg₂
  rw [← norm_iteratedFDeriv_fderiv (n := 2)]
  change h^2 * ‖iteratedFDeriv ℝ 2 B x‖ ≤ _
  calc
    _ ≤ h^2 * (‖B x‖ * (2 * ‖fderiv ℝ A x‖ * ‖fderiv ℝ B x‖ +
        ‖iteratedFDeriv ℝ 2 A x‖ * ‖B x‖)) := mul_le_mul_of_nonneg_left hInv (sq_nonneg _)
    _ = ‖B x‖ * (2 * (h * ‖fderiv ℝ A x‖) * (h * ‖fderiv ℝ B x‖) +
        (h^2 * ‖iteratedFDeriv ℝ 2 A x‖) * ‖B x‖) := by ring
    _ ≤ C * (2 * (M*C) * C + (M*C+M*C^2) * C) := by
      gcongr
    _ = _ := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.inverseChart_scaledJet_three_le
