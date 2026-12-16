import WolffUniformBallInteriorH2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section

set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped ContDiff NNReal Topology Gradient

namespace PLaplaceGenus.Wolff

variable {X F : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [ProperSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A fixed cutoff extends all locally smooth fields with common first-jet
bounds to globally smooth fields with a common Lipschitz bound. The patch
agrees with the original field on the inner ball and is constant off the
support of the cutoff. -/
theorem exists_smoothBall_patch_uniform
    (q : X) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (f₀ : F) (M₀ M₁ : ℝ) :
    ∃ χ : X → ℝ, ∃ L : ℝ≥0,
      ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ tsupport χ ⊆ ball q R ∧
      EqOn χ 1 (ball q r) ∧
      ∀ (f : X → F), ContDiffOn ℝ ∞ f (ball q R) →
        (∀ x ∈ ball q R, ‖f x‖ ≤ M₀) →
        (∀ x ∈ ball q R, ‖fderiv ℝ f x‖ ≤ M₁) →
        let g (x : X) := χ x • f x + (1 - χ x) • f₀
        ContDiff ℝ ∞ g ∧ LipschitzWith L g ∧ EqOn g f (ball q r) := by
  obtain ⟨_, _, hCut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := X)
  obtain ⟨χ, hχ, hRange, hEq, hSuppClosed, _, _⟩ :=
    hCut q hr (show r < (r + R) / 2 by linarith)
  have hSupp : tsupport χ ⊆ ball q R :=
    hSuppClosed.trans (closedBall_subset_ball (by linarith))
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall q ((r + R) / 2)).of_isClosed_subset (isClosed_tsupport χ) hSuppClosed
  obtain ⟨N, hN, _, hGrad⟩ := (hχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχc
  let P := M₁ + N * (M₀ + ‖f₀‖)
  let L := P.toNNReal
  refine ⟨χ, L, hχ, hRange, hSupp, hEq.mono ball_subset_closedBall, ?_⟩
  intro f hf hB₀ hB₁ g
  let u (x : X) := χ x • (f x - f₀)
  have hG (x : X) : g x = u x + f₀ := by
    change χ x • f x + (1 - χ x) • f₀ = χ x • (f x - f₀) + f₀
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hu : ContDiff ℝ ∞ u := (hf.sub contDiffOn_const).contDiff_smul_of_tsupport_subset
    isOpen_ball hχ.contDiffOn hSupp
  have hg : ContDiff ℝ ∞ g := by
    rw [show g = fun y => u y + f₀ from funext hG]
    exact hu.add contDiff_const
  refine ⟨hg, ?_, ?_⟩
  · apply lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable (by simp))
    intro x
    change ‖fderiv ℝ g x‖ ≤ (L : ℝ)
    have hfdG : fderiv ℝ g x = fderiv ℝ u x := by
      rw [show g = fun y => u y + f₀ from funext hG]
      exact ((hu.differentiable (by simp) x).hasFDerivAt.add_const f₀).fderiv
    rw [hfdG]
    by_cases hx : x ∈ ball q R
    · have hdχ := hχ.differentiable (by simp) x
      have hdf := (hf.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hx)
      have hdu := (hdχ.hasFDerivAt.smul (hdf.hasFDerivAt.sub_const f₀)).fderiv
      have hχ₁ : ‖χ x‖ ≤ 1 := by
        have h := hRange (mem_range_self x)
        rw [Real.norm_of_nonneg h.1]
        exact h.2
      have hdχN : ‖fderiv ℝ χ x‖ ≤ N := by
        simpa only [gradient, LinearIsometryEquiv.norm_map] using hGrad x
      rw [show fderiv ℝ u x = _ from hdu]
      calc
        _ ≤ ‖χ x‖ * ‖fderiv ℝ f x‖ + ‖fderiv ℝ χ x‖ * ‖f x - f₀‖ := by
          simpa only [norm_smul, ContinuousLinearMap.norm_smulRight_apply] using norm_add_le
            (χ x • fderiv ℝ f x) ((fderiv ℝ χ x).smulRight (f x - f₀))
        _ ≤ 1 * M₁ + N * (M₀ + ‖f₀‖) :=
          add_le_add (mul_le_mul hχ₁ (hB₁ x hx) (norm_nonneg _) zero_le_one)
            (mul_le_mul hdχN ((norm_sub_le _ _).trans (add_le_add (hB₀ x hx) le_rfl))
              (norm_nonneg _) hN)
        _ ≤ (L : ℝ) := by simpa only [one_mul] using Real.le_coe_toNNReal P
    · have hx' : x ∉ tsupport χ := fun h => hx (hSupp h)
      have hz : ∀ᶠ y in 𝓝 x, y ∉ tsupport χ := (isClosed_tsupport χ).isOpen_compl.mem_nhds hx'
      have he : u =ᶠ[𝓝 x] (fun _ => 0) := hz.mono fun y hy => by
        simp [u, image_eq_zero_of_notMem_tsupport hy]
      rw [he.fderiv_eq, show (fun _ : X => (0 : F)) = 0 from rfl, fderiv_zero]
      simpa only [Pi.zero_apply, norm_zero] using NNReal.coe_nonneg L
  · intro x hx
    have he : χ x = 1 := hEq (ball_subset_closedBall hx)
    change χ x • f x + (1 - χ x) • f₀ = f x
    simp [he]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_smoothBall_patch_uniform
