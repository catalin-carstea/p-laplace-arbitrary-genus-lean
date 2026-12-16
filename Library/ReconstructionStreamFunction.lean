import ReconstructionGradientHolderStream
import ReconstructionStreamFunctionPoincare

/-!
# Stream functions on the half-disc patch

Proof of `ReconstructionStreamFunctionPremise`. The flux `H`, continuous on the compact closed
patch, is extended continuously to the plane (Tietze); the extension is uniformly continuous on
the open patch and weakly divergence free there. The open patch is convex, open and nonempty,
so the Poincaré lemma for weakly divergence-free continuous fluxes
(`StreamFunction.exists_stream_of_weak_divergence_free`) gives a continuous `S` on the plane
with `dS = sfForm (H q)` on the open patch, and `sfForm (H q)` has components `rghRot (H q)`.
-/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem isClosed_rrClosedPatch (q₀ : ChartPlane) (r : ℝ) : IsClosed (rrClosedPatch q₀ r) :=
  isClosed_closedBall.inter (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))

theorem convex_rrPatch (q₀ : ChartPlane) (r : ℝ) : Convex ℝ (rrPatch q₀ r) := by
  refine (convex_ball q₀ r).inter ?_
  exact convex_halfSpace_gt (f := fun q : ChartPlane => q 0)
    ⟨fun x y => by simp, fun c x => by simp⟩ 0

theorem rrPatch_nonempty (q₀ : ChartPlane) {r : ℝ} (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r) :
    (rrPatch q₀ r).Nonempty := by
  refine ⟨q₀ + (r / 2) • e 0, ?_, ?_⟩
  · have he : ‖e 0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  · show 0 < (q₀ + (r / 2) • e 0) 0
    simp
    linarith

/-- **Stream functions on the half-disc patch** (`ReconstructionStreamFunctionPremise`). -/
theorem reconstructionStreamFunctionPremise : ReconstructionStreamFunctionPremise := by
  intro H q₀ r hq₀ hr hcont hweak
  set K := rrClosedPatch q₀ r with hK
  set U := rrPatch q₀ r with hU
  have hKcl : IsClosed K := isClosed_rrClosedPatch q₀ r
  have hKcpt : IsCompact K := (isCompact_closedBall q₀ r).inter_right
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
  have hUK : U ⊆ K := rrPatch_subset_rrClosedPatch q₀ r
  have hUo : IsOpen U := isOpen_rrPatch q₀ r
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hKcl ⟨K.domRestrict H, hcont.domRestrict⟩
  have hGH : ∀ q ∈ K, G q = H q := fun q hq => DFunLike.congr_fun hG ⟨q, hq⟩
  have hGu : UniformContinuousOn G U :=
    (hKcpt.uniformContinuousOn_of_continuous G.continuous.continuousOn).mono hUK
  have hGweak : ∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ U →
      (∫ q in U, fderiv ℝ φ q (WithLp.toLp 2 (G q))) = 0 := by
    intro φ hφ hφs
    rw [← hweak φ hφ hφs]
    refine setIntegral_congr_fun hUo.measurableSet fun q hq => ?_
    simp only [hGH q (hUK hq)]
  obtain ⟨S, hSc, hSd⟩ := StreamFunction.exists_stream_of_weak_divergence_free hUo
    (convex_rrPatch q₀ r) (rrPatch_nonempty q₀ hq₀ hr) G.continuous hGu hGweak
  refine ⟨S, hSc.continuousOn, fun q hq => ⟨(hSd q hq).differentiableAt, ?_⟩⟩
  funext i
  have hfd := (hSd q hq).fderiv
  fin_cases i
  · simp [chartDifferential, hfd, StreamFunction.sfForm_apply, rghRot_apply_zero,
      hGH q (hUK hq)]
  · simp [chartDifferential, hfd, StreamFunction.sfForm_apply, rghRot_apply_one,
      hGH q (hUK hq)]

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionStreamFunctionPremise
