import FlatHolderDirichletPotential
import FlatHolderForcingExtension
import DirichletPoissonHalfBallSchauder

noncomputable section

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 155000

open Function Filter Set Metric InnerProductSpace Laplacian TauCeti
open scoped ContDiff NNReal Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] D

local instance : NormedAddCommGroup H := ContinuousLinearMap.toNormedAddCommGroup

/-- Local planar Poisson solvability with homogeneous flat Dirichlet data, for any
Hölder forcing on a half-ball. The solution extends across the flat face with
classical first and second derivatives and a Hölder Hessian. -/
theorem exists_flatDirichlet_holder_solution (k : Fin 2) {α K M : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {r : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf : HolderOnWith K α f (flatPositive (flatCoordinateL k) (ball 0 (4 * r))))
    (hM : ∀ x ∈ flatPositive (flatCoordinateL k) (ball 0 (4 * r)), ‖f x‖ ≤ M) :
    ∃ u : E → ℝ, ContDiffOn ℝ 2 u (ball 0 r) ∧
      (∃ L : ℝ≥0, HolderOnWith L α (fderiv ℝ (fderiv ℝ u)) (ball 0 r)) ∧
      EqOn (Δ u) f (flatPositive (flatCoordinateL k) (ball 0 r)) ∧
      EqOn u 0 ({x : E | x k = 0} ∩ closedBall 0 r) := by
  obtain ⟨j, hj⟩ := exists_ne k
  obtain ⟨g, hg, hgM, hgF⟩ := exists_flatFaceForcing_extension k j hj hr hf
    (fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx)
  obtain ⟨C, hC⟩ := exists_flatForcingCorrection k j hα
  obtain ⟨q, dq, hq, hqD, hqH, hqK, _hqM, hq0, hqFace⟩ := hC hg hgM
  have hreadD : fderiv ℝ q = dq := funext fun x => (hqD x).fderiv
  have hreadH : fderiv ℝ (fderiv ℝ q) = hq := by
    rw [hreadD]
    exact funext fun x => (hqH x).fderiv
  have hqcD : ContDiff ℝ (0 + 1) (fderiv ℝ q) := by
    refine contDiff_succ_iff_fderiv.mpr ⟨?_, by simp, ?_⟩
    · rw [hreadD]
      exact fun x => (hqH x).differentiableAt
    · rw [hreadH]
      exact contDiff_zero.mpr (hqK.continuous hα)
  have hqc : ContDiff ℝ ((0 + 1) + 1) q :=
    contDiff_succ_iff_fderiv.mpr ⟨fun x => (hqD x).differentiableAt, by simp, hqcD⟩
  have hqd : (Δ q) = fun x => ∑ i : Fin 2,
      hq x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    funext x
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis q (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, hreadH]
  have hΔq : HolderWith (2 * (C * K)) α (Δ q) := by
    rw [hqd]
    exact holderWith_planarHessianTrace hqK
  let P := ball (0 : E) (2 * r) ∩ {x : E | 0 ≤ x k}
  have hP : P ⊆ flatPositive (flatCoordinateL k) (ball 0 (4 * r)) := by
    intro x hx
    exact ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩
  let F (x : E) := f x - Δ q x
  have hF : HolderOnWith (K + 2 * (C * K)) α F P :=
    (hf.mono hP).sub (hΔq.holderOnWith P)
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : E) (2 * r)).exists_bound_of_continuousOn
      (hΔq.continuous hα).continuousOn
  have hFM (x : E) (hx : x ∈ P) : ‖F x‖ ≤ (M + B.toNNReal : ℝ≥0) := by
    calc
      ‖F x‖ ≤ ‖f x‖ + ‖Δ q x‖ := norm_sub_le _ _
      _ ≤ (M + B.toNNReal : ℝ≥0) := by
        push_cast
        exact add_le_add (hM x (hP hx)) ((hB x (ball_subset_closedBall hx.1)).trans (Real.le_coe_toNNReal _))
  have hF0 (x : E) (hx : x ∈ ball (0 : E) (2 * r)) (hk : x k = 0) : F x = 0 := by
    change f x - Δ q x = 0
    rw [congrFun hqd x]
    rw [hqFace x hk, hgF x hx hk, sub_self]
  obtain ⟨F', K', M', hFK, hF'M, hF'S, hF'odd, hF'eq⟩ :=
    exists_compact_holder_odd_forcing_extension k hα1.le hr hF hFM hF0
  obtain ⟨v, hv, ⟨L, hL⟩, hvΔ, hv0⟩ :=
    exists_flatDirichlet_odd_holder_solution k (K := K') (M := M') hα hα1 hr hFK hF'M hF'S hF'odd
  let u := v + q
  have hu : ContDiffOn ℝ 2 u (ball 0 r) := hv.add hqc.contDiffOn
  have hHq := hqK.holderOnWith (ball (0 : E) r)
  have hH : EqOn (fderiv ℝ (fderiv ℝ u))
      (fun x => fderiv ℝ (fderiv ℝ v) x + hq x) (ball 0 r) := by
    intro x hx
    have hvx := hv.contDiffAt (isOpen_ball.mem_nhds hx)
    have he : fderiv ℝ u =ᶠ[𝓝 x] fderiv ℝ v + dq := by
      filter_upwards [isOpen_ball.eventually_mem hx] with y hy
      have hdy := (hv.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
      exact (hdy.hasFDerivAt.add (hqD y)).fderiv
    rw [he.fderiv_eq (𝕜 := ℝ)]
    exact ((hvx.hasFDerivAt_fderiv le_rfl).add (hqH x)).fderiv
  have hHL : HolderOnWith (L + C * K) α (fderiv ℝ (fderiv ℝ u)) (ball 0 r) := by
    have hh := hL.add hHq
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    rw [hH hx, hH hy]
    exact hh.dist_le hx hy
  refine ⟨u, hu, ⟨L + C * K, hHL⟩, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ ball (0 : E) r ∧ 0 ≤ x k := hx
    have hΔ := (hv.contDiffAt (isOpen_ball.mem_nhds hx'.1)).laplacian_add hqc.contDiffAt
    change Δ (v + q) x = f x
    rw [hΔ, hvΔ hx'.1, hF'eq ⟨ball_subset_closedBall hx'.1, hx'.2⟩]
    simp [F]
  · intro x hx
    change v x + q x = 0
    rw [hv0 hx, hq0 x hx.1]
    simp only [Pi.zero_apply, zero_add]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_flatDirichlet_holder_solution
