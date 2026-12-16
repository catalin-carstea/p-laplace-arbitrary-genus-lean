import SurfaceBoundarySmoothLiftLocalization
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Filter MeasureTheory TopologicalSpace TauCeti Set Metric
open scoped ENNReal ContDiff Gradient Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := ChartPlane
private abbrev F := NormalPlane
private abbrev H := chartNormalHalfSpace
private abbrev HN := normalHalfSpace (E := ℝ) 0
private abbrev i := chartToNormalPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

/-- Standard nested flat half-balls for the regularized difference
quotient, uniform Cordes localization and lower-exponent limit. -/
def flatChartHalfBall (z : E) (r : ℝ) : Opens E := H ⊓ ⟨ball z r, isOpen_ball⟩

theorem flatChartHalfBall_mono (z : E) {r R : ℝ} (h : r ≤ R) :
    flatChartHalfBall z r ≤ flatChartHalfBall z R := fun _ hx => ⟨hx.1, ball_subset_ball h hx.2⟩

theorem flatChartHalfBall_tangential_shift (x : E) (t : ℝ) : x + t • e 1 ∈ H ↔ x ∈ H := by
  change 0 < (x + t • e 1) 0 ↔ 0 < x 0
  simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply]

theorem flatChartHalfBall_eventually_tangential_shift (z : E) {r R : ℝ} (hrR : r < R) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), MapsTo (· + t • e 1) (flatChartHalfBall z r) (flatChartHalfBall z R) := by
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Iio (R - r) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hrR))
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht₀ x hx
  refine ⟨(flatChartHalfBall_tangential_shift x t).2 hx.1, mem_ball.2 ?_⟩
  have ht₀' : 0 < t := ht₀
  have ht₁ : t < R - r := ht
  have hd : dist (x + t • e 1) x = t := by
    rw [dist_eq_norm, add_comm x, add_sub_cancel_right, norm_smul, e.norm_eq_one, Real.norm_eq_abs,
      abs_of_pos ht₀', mul_one]
  have hD := dist_triangle (x + t • e 1) x z
  rw [hd] at hD
  linarith [mem_ball.mp hx.2]

theorem flatNormalHalfBall_preimage (z : E) (r : ℝ) :
    ((⟨ball (i z) r, isOpen_ball⟩ ⊓ HN : Opens F) : Set F) = i.symm ⁻¹' (flatChartHalfBall z r : Set E) := by
  ext x
  change (dist x (i z) < r ∧ 0 < x.fst) ↔ (0 < (i.symm x) 0 ∧ dist (i.symm x) z < r)
  have h₀ : (i.symm x) 0 = x.fst := by
    change _ = (i (i.symm x)).fst
    rw [i.apply_symm_apply]
    rfl
  rw [h₀, ← i.dist_map, i.apply_symm_apply, and_comm]

/-- The gradient and Hessian bounds needed for the squared-cutoff
estimate can be chosen simultaneously for every compact smooth cutoff. -/
theorem exists_cutoff_gradient_squaredHessian_bounds
    {η : F → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∃ B B₂ : ℝ, 0 ≤ B ∧ 0 ≤ B₂ ∧ (∀ x, ‖∇ η x‖ ≤ B) ∧
      ∀ x, ‖fderiv ℝ (∇ (fun y => η y ^ 2)) x‖ ≤ B₂ := by
  have hη₁ : ContDiff ℝ 1 η := hη.of_le (by simp)
  obtain ⟨B, hB, _, hg⟩ := hη₁.exists_abs_le_and_norm_gradient_le hηc
  let ζ := fun y => η y ^ 2
  have hζ : ContDiff ℝ ∞ ζ := hη.pow 2
  have hζc : HasCompactSupport ζ := hηc.of_isClosed_subset isClosed_closure
    (closure_mono fun x hx he => hx (by simp [ζ, he]))
  have hD : ContDiff ℝ ∞ (∇ ζ) :=
    (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv.contDiff.comp
      (hζ.fderiv_right (by simp))
  have hDc : HasCompactSupport (∇ ζ) := (hζc.fderiv ℝ).comp_left (map_zero _)
  obtain ⟨B₂, hB₂⟩ := (hDc.fderiv ℝ).exists_bound_of_continuous (hD.continuous_fderiv (by simp))
  exact ⟨B, B₂, hB, (norm_nonneg _).trans (hB₂ 0), hg, hB₂⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.flatChartHalfBall_tangential_shift
#print axioms PLaplaceGenus.flatChartHalfBall_eventually_tangential_shift
#print axioms PLaplaceGenus.flatNormalHalfBall_preimage
#print axioms PLaplaceGenus.exists_cutoff_gradient_squaredHessian_bounds
