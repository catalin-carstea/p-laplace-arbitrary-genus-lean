import WolffInteriorDriftH4

noncomputable section

set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 195000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory TopologicalSpace TauCeti TauCeti.PDE
open scoped Topology ENNReal NNReal ContDiff Gradient InnerProductSpace BigOperators

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

/-- The divergence of the conormal cutoff field has a common bound under
common operator-norm and Lipschitz bounds for the principal coefficients. -/
theorem exists_uniform_conormalCutoff_divergence_bound
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (M : ℝ) (K : ℝ≥0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {a : E → Matrix ι ι ℝ},
      (∀ x, ‖matrixBilinearForm (a x)‖ ≤ M) →
      (LipschitzWith K fun x => matrixBilinearForm (a x)) →
      ∀ x, ‖divMatrixGradient a ψ x‖ ≤ D := by
  have hgc : HasCompactSupport (∇ ψ) :=
    hψc.mono' fun x hx => by_contra fun h => hx (gradient_of_notMem_tsupport h)
  obtain ⟨Lg, hLg⟩ := (hψ.gradient_right (m := ∞) (by simp)).lipschitzWith_of_hasCompactSupport
    hgc (by simp)

  obtain ⟨N, hN₀, _, hN⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  let L := (M * (Lg : ℝ) + N * (K : ℝ)).toNNReal
  refine ⟨∑ i : ι, (L : ℝ) * ‖e i‖, Finset.sum_nonneg fun i _ => by positivity, ?_⟩
  intro a hM hK x
  let A (y : E) := matrixBilinearForm (a y)
  have hBil (T : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
      ‖T v w‖ ≤ ‖T‖ * ‖v‖ * ‖w‖ :=
    ((T v).le_opNorm w).trans (mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg _))
  have hLip (i : ι) : LipschitzWith L (fun y => A y (e i) (∇ ψ y)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm]
    have hEq : A y (e i) (∇ ψ y) - A z (e i) (∇ ψ z) =
        (A y - A z) (e i) (∇ ψ y) + A z (e i) (∇ ψ y - ∇ ψ z) := by
      simp only [sub_apply, map_sub]
      ring
    have hAd : ‖A y - A z‖ ≤ (K : ℝ) * dist y z := by
      have h := hK.dist_le_mul y z
      rw [dist_eq_norm] at h
      exact h
    have hGd : ‖∇ ψ y - ∇ ψ z‖ ≤ (Lg : ℝ) * dist y z := by
      rw [← dist_eq_norm]
      exact hLg.dist_le_mul y z
    have hAz : ‖A z‖ ≤ M := hM z
    have hM₀ : 0 ≤ M := (norm_nonneg (A z)).trans hAz
    have he : ‖e i‖ = 1 := (EuclideanSpace.basisFun ι ℝ).norm_eq_one i
    calc
      _ ≤ ‖(A y - A z) (e i) (∇ ψ y)‖ + ‖A z (e i) (∇ ψ y - ∇ ψ z)‖ := by
        rw [hEq]
        exact norm_add_le _ _
      _ ≤ ‖A y - A z‖ * ‖∇ ψ y‖ + ‖A z‖ * ‖∇ ψ y - ∇ ψ z‖ := by
        simpa only [he, mul_one] using
          add_le_add (hBil (A y - A z) (e i) (∇ ψ y)) (hBil (A z) (e i) (∇ ψ y - ∇ ψ z))
      _ ≤ ((K : ℝ) * dist y z) * N + M * ((Lg : ℝ) * dist y z) := by
        exact add_le_add (mul_le_mul hAd (hN y) (norm_nonneg _) (by positivity))
          (mul_le_mul hAz hGd (norm_nonneg _) hM₀)
      _ = (L : ℝ) * dist y z := by
        dsimp only [L]
        rw [Real.coe_toNNReal _ (by positivity)]
        ring
  rw [divMatrixGradient]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => norm_lineDeriv_le_of_lipschitz ℝ (hLip i))

variable [DecidableEq ι]

/-- Instantiate the H² interior estimate on a fixed nested pair of balls.
The resulting constant is common to all globally elliptic coefficient
fields with the stated common norm and Lipschitz bounds. -/
theorem exists_W2pInteriorEstimate_ball_uniform
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Opens E} (hVΩ : V ≤ Ω)
    {q : E} {r R : ℝ} (hV : (V : Set E) = ball q r) (hΩ : (Ω : Set E) = ball q R)
    (hr : 0 ≤ r) (hrR : r < R) {lo hi M : ℝ} {K : ℝ≥0}
    (hlo : 0 < lo) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : E → Matrix ι ι ℝ},
      UniformlyEllipticOn univ a lo hi →
      (∀ x, ‖matrixBilinearForm (a x)‖ ≤ M) →
      (LipschitzWith K fun x => matrixBilinearForm (a x)) →
      W2pInteriorEstimate (μ := μ) hVΩ a C := by
  obtain ⟨_, _, hCut⟩ := @exists_forall_contDiff_cutoff_closedBall E _ _ _
  obtain ⟨ψ, hψ, _, hEq, hSupp, _, _⟩ :=
    hCut q hr (show r < (r + R) / 2 by linarith)
  have hψc : HasCompactSupport ψ :=
    (isCompact_closedBall q ((r + R) / 2)).of_isClosed_subset (isClosed_tsupport ψ) hSupp
  have hψΩ : tsupport ψ ⊆ (Ω : Set E) := by
    rw [hΩ]
    exact hSupp.trans (closedBall_subset_ball (by linarith))
  have hψV : ∀ x ∈ V, ψ =ᶠ[𝓝 x] (fun _ => 1) := by
    intro x hx
    change x ∈ (V : Set E) at hx
    rw [hV] at hx
    have hBall : ball q r ∈ 𝓝 x := isOpen_ball.mem_nhds hx
    filter_upwards [hBall] with y hy
    exact hEq (ball_subset_closedBall hy)
  obtain ⟨N, hN, hψN, hdψN⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  obtain ⟨D, hD, hDiv⟩ := exists_uniform_conormalCutoff_divergence_bound hψ hψc M K
  obtain ⟨C, hC, hEst⟩ := exists_W2p_norm_of_weakEnergy_cutoff_uniform (μ := μ) hVΩ
    (Lam := hi) hlo (K := K) hM hN hD hψ hψc hψΩ hψV
    (fun x => by rw [Real.norm_eq_abs]; exact hψN x) hdψN
  exact ⟨C, hC, fun hell hMa hKa => hEst hell hMa hKa (hDiv hMa hKa)⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_conormalCutoff_divergence_bound
#print axioms PLaplaceGenus.Wolff.exists_W2pInteriorEstimate_ball_uniform
