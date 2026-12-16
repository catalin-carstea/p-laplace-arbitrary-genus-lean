import Proof.WolffModulatedCoordinateJacobian
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Matrix

open Set Matrix
open scoped Matrix
namespace PLaplaceGenus.Wolff

variable {Q : Type*} [TopologicalSpace Q]

/-- The exact modulated Jacobian has a uniform positive determinant on
compact slow sets and at every value of its fast phase. -/
theorem exists_adaptedJacobian_gap {p : ℝ} (hp : 1 < p)
    {K : Set Q} (hK : IsCompact K) (D : Q → Mat₂) (hD : ContinuousOn D K) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ h ∈ Ioc (0 : ℝ) ε, ∀ q ∈ K, ∀ φ : ℝ,
      c ≤ (adaptedLeadingJacobian p φ * (1 + h • D q)).det := by
  let tr (q : Q) := (D q 0 0) + (D q 1 1)
  have htr : ContinuousOn tr K := ((continuous_apply 0).comp_continuousOn
    ((continuous_apply 0).comp_continuousOn hD)).add ((continuous_apply 1).comp_continuousOn
      ((continuous_apply 1).comp_continuousOn hD))
  have hdet : ContinuousOn (fun q => (D q).det) K := (continuous_id.matrix_det : Continuous (Matrix.det : Mat₂ → ℝ)).comp_continuousOn hD
  obtain ⟨C,hC⟩ := hK.bddAbove_image htr.abs
  obtain ⟨B,hB⟩ := hK.bddAbove_image hdet.abs
  let A := max 1 (max C B)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let ε := min 1 (1/(4*A))
  let c := (Real.sqrt (p-1) / max 1 (p-1)) / 2
  have hc₀ : 0 < Real.sqrt (p-1) / max 1 (p-1) := (adaptedLeadingJacobian_det_lower hp 0).1
  refine ⟨ε,c,lt_min zero_lt_one (by positivity),half_pos hc₀,?_⟩
  intro h hh q hq φ
  have hh₁ : h ≤ 1 := hh.2.trans (min_le_left _ _)
  have hhA : h ≤ 1/(4*A) := hh.2.trans (min_le_right _ _)
  have hsmall : 2*h*A ≤ 1/2 := by
    have hx := (le_div_iff₀ (by positivity : 0 < 4*A)).mp hhA
    linarith only [show h*(4*A) = 4*(h*A) by ring, hx,
      show 2*h*A = 2*(h*A) by ring]
  have htrB : |tr q| ≤ A := (hC (mem_image_of_mem _ hq)).trans
    ((le_max_left C B).trans (le_max_right _ _))
  have hdetB : |(D q).det| ≤ A := (hB (mem_image_of_mem _ hq)).trans
    ((le_max_right C B).trans (le_max_right _ _))
  have hP := det_slowModulation_ge_half (D q) hh.1.le hh₁ htrB hdetB hsmall
  rw [Matrix.det_mul]
  have hGap := (adaptedLeadingJacobian_det_lower hp φ).2
  calc
    c = (Real.sqrt (p-1) / max 1 (p-1)) * (1/2) := by dsimp [c]; ring
    _ ≤ _ := mul_le_mul hGap hP (by norm_num) (hc₀.le.trans hGap)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_adaptedJacobian_gap
