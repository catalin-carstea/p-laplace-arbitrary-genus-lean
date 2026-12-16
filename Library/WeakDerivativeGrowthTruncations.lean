module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology NNReal

namespace PLaplaceGenus

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 5000000 in
/-- Smooth radial truncation preserves quadratic value growth and
linear differential growth, uniformly in the truncation radius. -/
theorem exists_c1_bounded_derivative_approximations_of_quadratic_growth
    {g : F → G} (hg : ContDiff ℝ 1 g) {M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ x, ‖g x‖ ≤ M * (1 + ‖x‖^2))
    (hD : ∀ x, ‖fderiv ℝ g x‖ ≤ M * (1 + ‖x‖)) :
    ∃ gn : ℕ → F → G, ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ContDiff ℝ 1 (gn n)) ∧
      (∀ n, ∃ Mn : ℝ≥0, ∀ x, ‖fderiv ℝ (gn n) x‖₊ ≤ Mn) ∧
      (∀ n x, ‖gn n x‖ ≤ M * (1 + ‖x‖^2)) ∧
      (∀ n x, ‖fderiv ℝ (gn n) x‖ ≤ C * (1 + ‖x‖)) ∧
      (∀ x, ∀ᶠ n : ℕ in atTop, gn n x = g x ∧ fderiv ℝ (gn n) x = fderiv ℝ g x) := by
  let χ : ContDiffBump (0 : F) := ⟨1, 2, by norm_num, by norm_num⟩
  have hχ₁ : ContDiff ℝ 1 (χ : F → ℝ) := χ.contDiff
  obtain ⟨A, hA⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχ₁.continuous_fderiv one_ne_zero)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  let R := fun n : ℕ => (n : ℝ) + 1
  have hR₁ (n : ℕ) : 1 ≤ R n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hR₀ (n : ℕ) : 0 < R n := zero_lt_one.trans_le (hR₁ n)
  let S := fun n => (R n)⁻¹ • ContinuousLinearMap.id ℝ F
  let ψ := fun n x => χ (S n x)
  let gn := fun n x => ψ n x • g x
  let C := M * (1 + 2 * A)
  have hψ (n : ℕ) : ContDiff ℝ 1 (ψ n) := hχ₁.comp (S n).contDiff
  have hψ_rng (n : ℕ) (x : F) : 0 ≤ ψ n x ∧ ψ n x ≤ 1 := ⟨χ.nonneg, χ.le_one⟩
  have hψD (n : ℕ) (x : F) : ‖fderiv ℝ (ψ n) x‖ ≤ (R n)⁻¹ * A := by
    have hd := (((hχ₁.differentiable one_ne_zero) (S n x)).hasFDerivAt.comp x
      (S n).hasFDerivAt).fderiv
    change fderiv ℝ (ψ n) x = _ at hd
    rw [hd]
    calc
      _ ≤ ‖fderiv ℝ (χ : F → ℝ) (S n x)‖ * ‖S n‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ A * (R n)⁻¹ := by
        apply mul_le_mul (hA (S n x)) _ (norm_nonneg _) hA₀
        dsimp only [S]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR₀ n).le)]
        exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      _ = _ := mul_comm _ _
  have hgn (n : ℕ) : ContDiff ℝ 1 (gn n) := (hψ n).smul hg
  have hgnVal (n : ℕ) (x : F) : ‖gn n x‖ ≤ M * (1 + ‖x‖^2) := by
    change ‖ψ n x • g x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hψ_rng n x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ_rng n x).2).trans (hG x)
  have hOff (n : ℕ) : tsupport (gn n) ⊆ closedBall (0 : F) (2 * R n) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hout
    have hs : ‖S n x‖ ≥ 2 := by
      have h : 2 * R n ≤ ‖x‖ := by
        rw [mem_closedBall, dist_zero_right, not_le] at hout
        exact hout.le
      simp only [S, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hR₀ n).le), ← div_eq_inv_mul]
      exact (le_div_iff₀ (hR₀ n)).2 h
    have hnot : S n x ∉ support χ := by
      rw [χ.support_eq, mem_ball, dist_zero_right]
      exact not_lt_of_ge hs
    exact hx (by simp only [gn, ψ, notMem_support.mp hnot, zero_smul])
  have hgnD (n : ℕ) (x : F) : ‖fderiv ℝ (gn n) x‖ ≤ C * (1 + ‖x‖) := by
    by_cases hB : x ∈ closedBall (0 : F) (2 * R n)
    · have hBx : ‖x‖ ≤ 2 * R n := by simpa only [mem_closedBall, dist_zero_right] using hB
      have hd := (fderiv_fun_smul ((hψ n).differentiable one_ne_zero x) (hg.differentiable one_ne_zero x))
      change fderiv ℝ (gn n) x = _ at hd
      have hQ : (R n)⁻¹ * (1 + ‖x‖ ^ 2) ≤ 1 + 2 * ‖x‖ := by
        rw [← div_eq_inv_mul, div_le_iff₀ (hR₀ n)]
        have h2 := mul_le_mul_of_nonneg_right hBx (norm_nonneg x)
        nlinarith [hR₁ n]
      rw [hd]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_of_nonneg (hψ_rng n x).1,
        ContinuousLinearMap.norm_smulRight_apply]
      calc
        _ ≤ M * (1 + ‖x‖) + ((R n)⁻¹ * A) * (M * (1 + ‖x‖^2)) :=
          add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hψ_rng n x).2).trans (hD x))
            (mul_le_mul (hψD n x) (hG x) (norm_nonneg _) (by positivity))
        _ = M * (1 + ‖x‖) + (A * M) * ((R n)⁻¹ * (1 + ‖x‖^2)) := by ring
        _ ≤ M * (1 + ‖x‖) + (A * M) * (1 + 2 * ‖x‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hQ (by positivity))
        _ ≤ _ := by dsimp only [C]; nlinarith [mul_nonneg hA₀ hM]
    · rw [fderiv_of_notMem_tsupport ℝ (fun h => hB (hOff n h)), norm_zero]
      dsimp only [C]
      positivity
  refine ⟨gn, C, by dsimp only [C]; positivity, hgn, ?_, hgnVal, hgnD, ?_⟩
  · intro n
    refine ⟨(C * (1 + 2 * R n)).toNNReal, fun x => ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    by_cases hx : x ∈ closedBall (0 : F) (2 * R n)
    · have hx' : ‖x‖ ≤ 2 * R n := by simpa only [mem_closedBall, dist_zero_right] using hx
      exact (hgnD n x).trans ((mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [C]; positivity)).trans
        (Real.le_coe_toNNReal _))
    · rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hOff n h)), norm_zero]
      exact NNReal.coe_nonneg _
  · intro x
    have hRinf : Tendsto R atTop atTop := tendsto_atTop_mono
      (show (fun n : ℕ => (n : ℝ)) ≤ R from fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
    filter_upwards [hRinf.eventually_gt_atTop ‖x‖] with n hn
    have hball : x ∈ ball (0 : F) (R n) := by
      rwa [mem_ball, dist_zero_right]
    have hnear : gn n =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_ball.mem_nhds hball] with y hy
      have hy' : ‖y‖ < R n := by simpa only [mem_ball, dist_zero_right] using hy
      have hnrm : ‖S n y‖ ≤ 1 := by
        simp only [S, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (hR₀ n).le), ← div_eq_inv_mul]
        exact (div_le_one₀ (hR₀ n)).2 hy'.le
      have hχy : χ (S n y) = 1 := χ.one_of_mem_closedBall
        (by simpa only [mem_closedBall, dist_zero_right] using hnrm)
      simp only [gn, ψ, hχy, one_smul]
    exact ⟨hnear.eq_of_nhds, hnear.fderiv_eq⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_c1_bounded_derivative_approximations_of_quadratic_growth
