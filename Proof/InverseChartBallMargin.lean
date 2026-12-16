import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open Filter Function Metric Set
open scoped NNReal Topology

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

set_option linter.deprecated false in
/-- A uniform first-derivative bound of the inverse on the image of a
fixed open set gives a uniform ball margin around the image of a fixed
compact subset. No convexity of the chart image is required. -/
theorem exists_uniform_ball_image_margin {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {A : ℝ≥0} (hA : 1 ≤ A) :
    ∃ η : ℝ, 0 < η ∧ ∀ F : E ≃ₜ E,
      (∀ x ∈ F '' U, DifferentiableAt ℝ (F.symm : E → E) x ∧
        ‖fderiv ℝ (F.symm : E → E) x‖₊ ≤ A) →
      ∀ q ∈ K, closedBall (F q) η ⊆ F '' U := by
  obtain ⟨r,hr,hThick⟩ := hK.exists_cthickening_subset_open hU hKU
  have hA' : 0 < (A : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hA)
  let η := r / (2 * A)
  have hη : 0 < η := by positivity
  refine ⟨η,hη,fun F hF q hq y hy => ?_⟩
  by_contra hyOut
  let S := F '' U
  have hS : IsOpen S := F.isOpenMap _ hU
  have hbase : F q ∈ S := mem_image_of_mem _ (hKU hq)
  have hC : IsClosed Sᶜ := hS.isClosed_compl
  have hNe : (Sᶜ).Nonempty := ⟨y,hyOut⟩
  let d := infDist (F q) Sᶜ
  have hd : 0 < d := (hC.notMem_iff_infDist_pos hNe).mp (by simpa using hbase)
  obtain ⟨z,hz,hDist⟩ := hC.exists_infDist_eq_dist hNe (F q)
  have hdη : d ≤ η := (infDist_le_dist_of_mem hyOut).trans (by simpa only [dist_comm] using (mem_closedBall.mp hy))
  have hBall : ball (F q) d ⊆ S := by
    intro x hx
    by_contra hxS
    exact (not_lt_of_ge (infDist_le_dist_of_mem (show x ∈ Sᶜ from hxS)))
      (by simpa only [dist_comm] using (mem_ball.mp hx))
  have hL : LipschitzOnWith A (F.symm : E → E) (ball (F q) d) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x hx => (hF x (hBall hx)).1)
      (fun x hx => (hF x (hBall hx)).2) (convex_ball _ _)
  have hLc := hL.closure F.symm.continuous.continuousOn
  rw [closure_ball _ hd.ne'] at hLc
  have hzBall : z ∈ closedBall (F q) d := by
    rw [mem_closedBall,dist_comm]
    exact hDist.ge
  have hNorm := hLc.dist_le_mul (x := z) (y := F q) hzBall (mem_closedBall_self hd.le)
  rw [F.symm_apply_apply,dist_comm z (F q),← hDist] at hNorm
  have hηread : (A : ℝ) * η = r/2 := by
    dsimp [η]
    field_simp
  have hqz : dist (F.symm z) q ≤ r :=
    hNorm.trans ((mul_le_mul_of_nonneg_left hdη hA'.le).trans
      (hηread.symm ▸ (half_le_self hr.le)))
  have hzU : F.symm z ∈ U := hThick (mem_cthickening_of_dist_le _ _ _ _ hq hqz)
  exact hz ⟨F.symm z,hzU,F.apply_symm_apply z⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_ball_image_margin
