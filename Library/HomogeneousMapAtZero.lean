import HomogeneousMapGrowth

open Set Function Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace PLaplaceGenus

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 6000000 in
/-- A fiber-homogeneous map of degree greater than one that is C¹
off the zero fiber extends C¹ over that fiber with zero derivative. -/
theorem contDiff_one_of_fiber_homogeneous
    {f : X × E → F} {d : ℝ} (hd : 1 < d)
    (hzero : ∀ x, f (x, (0 : E)) = 0)
    (hf : ContDiffOn ℝ 1 f {u : X × E | u.2 ≠ 0})
    (hscale : ∀ x z (r : ℝ), 0 < r → f (x, r • z) = r^d • f (x, z)) :
    ContDiff ℝ 1 f ∧ ∀ x : X, HasFDerivAt f (0 : X × E →L[ℝ] F) (x, 0) := by
  let W : Set (X × E) := {u | u.2 ≠ 0}
  have hWo : IsOpen W := isOpen_ne_fun continuous_snd continuous_const
  have hdif (u : X × E) (hu : u.2 ≠ 0) : DifferentiableAt ℝ f u :=
    (hf.differentiableOn one_ne_zero u hu).differentiableAt (hWo.mem_nhds hu)
  have hAtZero (x : X) : HasFDerivAt f (0 : X × E →L[ℝ] F) (x, (0 : E)) := by
    obtain ⟨C, hC, hbound⟩ := exists_growth_constants_of_fiber_homogeneous hd.le hzero hf hscale
      (isCompact_closedBall x 1)
    let q : X × E := (x, 0)
    have hfst : ∀ᶠ y in 𝓝 q, y.1 ∈ closedBall x 1 :=
      (continuous_fst.continuousAt (x := q)).tendsto (closedBall_mem_nhds x zero_lt_one)
    have hlim : Tendsto (fun y : X × E => C * ‖y - q‖ ^ (d - 1)) (𝓝 q) (𝓝 0) := by
      have hsec : ContinuousAt (fun y : X × E => y - q) q := continuousAt_id.sub continuousAt_const
      have h := (hsec.norm.rpow_const (Or.inr (by linarith : 0 ≤ d - 1))).tendsto
      have hdp : 0 < d - 1 := sub_pos.mpr hd
      simpa only [sub_self, norm_zero, Real.zero_rpow hdp.ne', mul_zero] using
        (tendsto_const_nhds (x := C)).mul h
    rw [hasFDerivAt_iff_tendsto]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [hfst] with y hy
    rw [zero_apply, sub_zero, hzero x, sub_zero]
    rcases eq_or_ne y q with rfl | hne
    · rw [sub_self, norm_zero, inv_zero, zero_mul]
      positivity
    have hn : 0 < ‖y - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hnorm : ‖y.2‖ ≤ ‖y - q‖ := by simpa only [Prod.snd_sub, q, sub_zero] using norm_snd_le (y - q)
    have hPow := Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith : 0 ≤ d)
    calc
      _ ≤ ‖y - q‖⁻¹ * (C * ‖y.2‖ ^ d) :=
        mul_le_mul_of_nonneg_left (hbound y.1 hy y.2).1 (inv_nonneg.mpr hn.le)
      _ ≤ ‖y - q‖⁻¹ * (C * ‖y - q‖ ^ d) := by gcongr
      _ = _ := by
        have h : ‖y - q‖⁻¹ * ‖y - q‖ ^ d = ‖y - q‖ ^ (d - 1) := by
          rw [← div_eq_inv_mul, Real.rpow_sub hn, Real.rpow_one]
        rw [mul_left_comm, h]
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun u => ?_, continuous_iff_continuousAt.2 fun u => ?_⟩, hAtZero⟩
  · rcases u with ⟨x, z⟩
    rcases eq_or_ne z 0 with rfl | hz
    · exact (hAtZero x).differentiableAt
    · exact hdif (x, z) hz
  · rcases u with ⟨x, z⟩
    rcases eq_or_ne z 0 with rfl | hz
    · let q : X × E := (x, 0)
      obtain ⟨C, hC, hbound⟩ := exists_growth_constants_of_fiber_homogeneous hd.le hzero hf hscale
        (isCompact_closedBall x 1)
      have hfst : ∀ᶠ y in 𝓝 q, y.1 ∈ closedBall x 1 :=
        (continuous_fst.continuousAt (x := q)).tendsto (closedBall_mem_nhds x zero_lt_one)
      have hlim₁ : Tendsto (fun y : X × E => ‖y.2‖ ^ d) (𝓝 q) (𝓝 0) := by
        simpa only [q, norm_zero, Real.zero_rpow (show 0 < d from by linarith).ne'] using
          ((continuous_snd.continuousAt (x := q)).norm.rpow_const (Or.inr (by linarith : 0 ≤ d))).tendsto
      have hlim₂ : Tendsto (fun y : X × E => ‖y.2‖ ^ (d - 1)) (𝓝 q) (𝓝 0) := by
        simpa only [q, norm_zero, Real.zero_rpow (sub_pos.mpr hd).ne'] using
          ((continuous_snd.continuousAt (x := q)).norm.rpow_const (Or.inr (by linarith : 0 ≤ d - 1))).tendsto
      have hlim : Tendsto (fun y : X × E => C * (‖y.2‖ ^ d + ‖y.2‖ ^ (d - 1))) (𝓝 q) (𝓝 0) := by
        simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := C)).mul (hlim₁.add hlim₂)
      rw [ContinuousAt, (hAtZero x).fderiv, tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [hfst] with y hy
      rcases y with ⟨x', z'⟩
      rcases eq_or_ne z' 0 with rfl | hz'
      · rw [(hAtZero x').fderiv, norm_zero]
        positivity
      · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        refine ((hbound x' hy z').2 hz' v).trans ?_
        rw [mul_assoc, add_mul]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) (by positivity))
            (mul_le_mul_of_nonneg_left (norm_snd_le v) (by positivity))) hC
    · exact (hf.continuousOn_fderiv_of_isOpen hWo le_rfl).continuousAt (hWo.mem_nhds hz)

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiff_one_of_fiber_homogeneous
