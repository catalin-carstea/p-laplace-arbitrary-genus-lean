import SurfaceC1RectangleTrial

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Matrix Metric
open scoped Manifold ContDiff ENNReal NNReal BigOperators Topology Gradient

noncomputable section

namespace PLaplaceGenus

private abbrev Plane := ℝ × ℝ

/-- Pull back a fixed model at scale ε with its center at the chosen face point. -/
def boundaryModelPullback (ε y₀ : ℝ) (q : Plane) : Plane :=
  ε⁻¹ • (q - (0, y₀))

theorem contDiff_boundaryModelPullback (ε y₀ : ℝ) :
    ContDiff ℝ 1 (boundaryModelPullback ε y₀) :=
  (contDiff_id.sub contDiff_const).const_smul _

/-- The support of an actual dilated compact test eventually lies in any
ambient chart neighborhood of its face center. -/
theorem eventually_boundaryModel_support_subset
    {E : Type*} [Zero E] {φ : Plane → E} (hφ : HasCompactSupport φ)
    {U : Set Plane} (hU : IsOpen U) {y₀ : ℝ} (hy : (0, y₀) ∈ U) :
    ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, tsupport (φ ∘ boundaryModelPullback ε y₀) ⊆ U := by
  obtain ⟨B, hB⟩ := hφ.isCompact.isBounded.exists_norm_le
  let K := max B 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hy)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ε ∈ ball 0 (δ / K) :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 (div_pos hδ hK))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ε ∈ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
  filter_upwards [hsmall, hpos] with ε hε hεpos
  intro q hq
  have hz := tsupport_comp_subset_preimage φ (contDiff_boundaryModelPullback ε y₀).continuous hq
  change boundaryModelPullback ε y₀ q ∈ tsupport φ at hz
  have hB' : ‖boundaryModelPullback ε y₀ q‖ ≤ K := (hB _ hz).trans (le_max_left _ _)
  have hεpos' : 0 < ε := hεpos
  have hεK : ‖ε‖ * K < δ := by
    rw [mem_ball, dist_zero_right, lt_div_iff₀ hK] at hε
    exact hε
  apply hδU
  rw [mem_ball, dist_eq_norm]
  have heq : q - ((0 : ℝ), y₀) = ε • boundaryModelPullback ε y₀ q := by
    rw [boundaryModelPullback, smul_smul, mul_inv_cancel₀ hεpos'.ne', one_smul]
  rw [heq, norm_smul]
  exact (mul_le_mul_of_nonneg_left hB' (norm_nonneg _)).trans_lt hεK

/-- Pullback scales both normal-first covector components by ε⁻¹. -/
theorem rectangleTrialCovector_boundaryModelPullback {φ : Plane → ℝ}
    (hφ : Differentiable ℝ φ) (ε y₀ : ℝ) (q : Plane) :
    rectangleTrialCovector (φ ∘ boundaryModelPullback ε y₀) q =
      ε⁻¹ • rectangleTrialCovector φ (boundaryModelPullback ε y₀ q) := by
  have h := ((hφ (boundaryModelPullback ε y₀ q)).hasFDerivAt.comp q
    (((hasFDerivAt_id q).sub_const ((0 : ℝ), y₀)).const_smul ε⁻¹)).fderiv
  change fderiv ℝ (φ ∘ boundaryModelPullback ε y₀) q = _ at h
  rw [rectangleTrialCovector, h]
  funext i
  fin_cases i <;> simp [rectangleTrialCovector]

end PLaplaceGenus

#print axioms PLaplaceGenus.eventually_boundaryModel_support_subset
#print axioms PLaplaceGenus.rectangleTrialCovector_boundaryModelPullback
