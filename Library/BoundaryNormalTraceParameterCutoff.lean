import HalfBallTrace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus

private abbrev F := NormalPlane
private abbrev N₀ : F := WithLp.toLp 2 (1, 0)
private abbrev N₁ : F := WithLp.toLp 2 (0, 1)
private abbrev facePoint (y : ℝ) : F := WithLp.toLp 2 (0, y)

theorem normalPlane_dist_le_add {z : F} (hz : z.fst = 0) (t y : ℝ) :
    dist (WithLp.toLp 2 (t, y) : F) z ≤ |t| + |y - z.snd| := by
  have hz' : z = facePoint z.snd := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext hz rfl
  rw [dist_eq_norm, show (WithLp.toLp 2 (t, y) : F) - z = WithLp.toLp 2 (t, y - z.snd) by
    rw [← WithLp.toLp_sub]
    apply WithLp.ofLp_injective 2
    exact Prod.ext (by simp [hz]) rfl]
  calc
    _ = ‖(WithLp.toLp 2 (t, 0) : F) + WithLp.toLp 2 (0, y - z.snd)‖ := by
      rw [← WithLp.toLp_add]
      simp
    _ ≤ _ := by
      simpa only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, Real.norm_eq_abs] using
        norm_add_le (WithLp.toLp 2 (t, 0) : F) (WithLp.toLp 2 (0, y - z.snd))

theorem normalPlane_face_dist {z : F} (hz : z.fst = 0) (y : ℝ) :
    dist (facePoint y) z = |y - z.snd| := by
  rw [dist_eq_norm, show facePoint y - z = WithLp.toLp 2 (0, y - z.snd) by
    rw [← WithLp.toLp_sub]
    apply WithLp.ofLp_injective 2
    exact Prod.ext (by simp [hz]) rfl, WithLp.norm_toLp_snd, Real.norm_eq_abs]

set_option maxHeartbeats 3200000 in
/-- Extend the tangential derivative of the smooth trace to a compactly
supported C¹ parameter. It is independent of the normal coordinate on
the trace strip and the inner half-ball where the distortion is used. -/
theorem exists_boundaryTraceParameter_cutoff
    {z : F} (hz : z.fst = 0) {r : ℝ} (hr : 0 < r) {g : F → ℝ} (hg : ContDiff ℝ 2 g) :
    let β := fun y : ℝ => deriv (g ∘ facePoint) y
    let O := Metric.ball z.snd (r / 4)
    ∃ B : F → ℝ, ∃ M L : ℝ,
      0 < M ∧ 0 ≤ L ∧ ContDiff ℝ 1 B ∧ HasCompactSupport B ∧
      (∀ t ∈ Ioo (0 : ℝ) (r / 4), ∀ y ∈ O, B (WithLp.toLp 2 (t, y)) = β y) ∧
      (∀ x ∈ ball z (r / 16), x.fst = 0 → B x = (∇ g x).snd) ∧
      ∀ x ∈ ball z (r / 16), |B x| < M ∧ (fderiv ℝ B x) N₀ = 0 ∧ |(fderiv ℝ B x) N₁| ≤ L := by
  intro β O
  let j : ℝ →L[ℝ] F := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have hj (y : ℝ) : j y = facePoint y := rfl
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hβ : ContDiff ℝ 1 β := by
    have hu : ContDiff ℝ 2 (g ∘ facePoint) := hg.comp j.contDiff
    exact (contDiff_succ_iff_deriv.1 hu).2.2
  have hread (y : ℝ) : β y = (∇ g (facePoint y)).snd := by
    have h := ((hg₁.differentiable one_ne_zero (j y)).hasFDerivAt.comp_hasDerivAt y j.hasDerivAt).deriv
    change β y = fderiv ℝ g (facePoint y) (facePoint 1) at h
    calc
      β y = fderiv ℝ g (facePoint y) (facePoint 1) := h
      _ = inner ℝ (∇ g (facePoint y)) (facePoint 1) := by
        rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
      _ = _ := by
        have hproj (x : F) : inner ℝ x (facePoint 1) = x.snd := by
          simp [facePoint, WithLp.prod_inner_apply]
        exact hproj (∇ g (facePoint y))
  let χ : ContDiffBump z := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
  let B := fun x : F => χ x * β x.snd
  let A := fun x : F => β x.snd
  let L₁ := WithLp.sndL 2 ℝ ℝ ℝ
  have hA : ContDiff ℝ 1 A := hβ.comp L₁.contDiff
  have hB : ContDiff ℝ 1 B := (χ.contDiff.of_le (by simp : 1 ≤ (∞ : ℕ∞ω))).mul hA
  have hBc : HasCompactSupport B := χ.hasCompactSupport.mul_right
  obtain ⟨M, hM, hM₀, hM₁⟩ := hB.exists_abs_le_and_norm_gradient_le hBc
  refine ⟨B, M + 1, M, by positivity, hM, hB, hBc, ?_, ?_, ?_⟩
  · intro t ht y hy
    have hz' : dist (WithLp.toLp 2 (t, y) : F) z < r / 2 := by
      have hy' : |y - z.snd| < r / 4 := by simpa [O, Real.dist_eq] using hy
      have h := normalPlane_dist_le_add hz t y
      rw [abs_of_pos ht.1] at h
      linarith [ht.2]
    change χ (WithLp.toLp 2 (t, y)) * β y = β y
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz'), one_mul]
  · intro x hx hx₀
    have hxx : facePoint x.snd = x := by apply WithLp.ofLp_injective 2; exact Prod.ext hx₀.symm rfl
    have hx' : x ∈ closedBall z (r / 2) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)
    change χ x * β x.snd = _
    rw [χ.one_of_mem_closedBall hx', one_mul, hread, hxx]
  · intro x hx
    have hx' : x ∈ ball z (r / 2) := ball_subset_ball (by linarith) hx
    have hEq : B =ᶠ[𝓝 x] A := by
      filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
      exact show χ y * β y.snd = β y.snd by
        rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    have hAn : fderiv ℝ A x N₀ = 0 := by
      have h := ((hβ.differentiable one_ne_zero (L₁ x)).hasFDerivAt.comp x L₁.hasFDerivAt).fderiv
      change fderiv ℝ A x = (fderiv ℝ β (x.snd)).comp L₁ at h
      rw [h]
      simp [L₁, N₀]
    have hGrad : ‖fderiv ℝ B x‖ ≤ M := by simpa only [norm_gradient_eq_norm_fderiv] using hM₁ x
    refine ⟨(hM₀ x).trans_lt (lt_add_one M), by rw [hEq.fderiv_eq]; exact hAn, ?_⟩
    rw [← Real.norm_eq_abs]
    have h := (fderiv ℝ B x).le_opNorm N₁
    have hN : ‖N₁‖ = 1 := by simp [N₁, WithLp.norm_toLp_snd]
    rw [hN, mul_one] at h
    exact h.trans hGrad

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundaryTraceParameter_cutoff
