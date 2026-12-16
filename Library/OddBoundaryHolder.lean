import FlatBoundaryParity
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

noncomputable section

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Metric TauCeti
open scoped NNReal Topology ContDiff

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "M" => E [×2]→L[ℝ] ℝ

private theorem flatOddExtension_reflection_eq_neg (k : Fin 2)
    {u : E → ℝ} {x : E} (hx : x k = 0 → u x = 0) :
    flatOddExtension k u (flatReflection k x) = -flatOddExtension k u x := by
  rcases lt_trichotomy (x k) 0 with hneg | hzero | hpos
  · simp [flatOddExtension, hneg.le, hneg.not_ge]
  · simp [flatOddExtension, hzero, hx hzero]
  · have hn : ¬0 ≤ -(x k) := by simpa using hpos
    simp [flatOddExtension, hpos.le, hn]

/-- The reflected Hessian is Hölder on a full smaller closed ball if its
reading is Hölder on the positive half of that ball. The opposite half
has the same bound, and a segment crossing the face costs at most a
factor of two. -/
theorem holderOnWith_iteratedFDeriv_flatOddExtension_of_positive
    (k : Fin 2) {u : E → ℝ} {R r : ℝ} (hr : r < R)
    (hz : ∀ x ∈ ball (0 : E) R, x k = 0 → u x = 0)
    {α C : ℝ≥0}
    (h : HolderOnWith C α (iteratedFDeriv ℝ 2 (flatOddExtension k u))
      (flatPositive (flatCoordinateL k) (closedBall 0 r))) :
    HolderOnWith (2 * C) α (iteratedFDeriv ℝ 2 (flatOddExtension k u)) (closedBall 0 r) := by
  let ρ := flatReflection k
  let L : E →L[ℝ] E := ρ.toContinuousLinearEquiv.toContinuousLinearMap
  let P : M →L[ℝ] M := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ) (fun _ : Fin 2 => L)
  let v := flatOddExtension k u
  let H := iteratedFDeriv ℝ 2 v
  have hL : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [L]
  have hP : ‖P‖ ≤ 1 := by
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le _ _).trans
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hL)
  have he (x : E) (hx : x ∈ ball (0 : E) R) : H x = -P (H (ρ x)) := by
    have hf : v ∘ ρ =ᶠ[𝓝 x] -v :=
      (isOpen_ball.eventually_mem hx).mono fun y hy =>
        flatOddExtension_reflection_eq_neg k (hz y hy)
    have hjet := (hf.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds
    change iteratedFDeriv ℝ 2 (v ∘ ρ.toContinuousLinearEquiv) x =
      iteratedFDeriv ℝ 2 (-v) x at hjet
    rw [ρ.toContinuousLinearEquiv.iteratedFDeriv_comp_right, iteratedFDeriv_neg] at hjet
    have hh := congrArg Neg.neg hjet
    simpa only [H, P, L, ContinuousMultilinearMap.compContinuousLinearMapL_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv, Pi.neg_apply, neg_neg] using hh.symm
  have hm : HolderOnWith C α H (flatNegative (flatCoordinateL k) (closedBall 0 r)) := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    have hx' : x ∈ closedBall 0 r ∧ x k ≤ 0 := hx
    have hy' : y ∈ closedBall 0 r ∧ y k ≤ 0 := hy
    have hxρ : ρ x ∈ flatPositive (flatCoordinateL k) (closedBall 0 r) := by
      exact ⟨by simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx'.1,
        by
          change 0 ≤ ρ x k
          simpa only [ρ, flatReflection_same, neg_nonneg] using hx'.2⟩
    have hyρ : ρ y ∈ flatPositive (flatCoordinateL k) (closedBall 0 r) := by
      exact ⟨by simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hy'.1,
        by
          change 0 ≤ ρ y k
          simpa only [ρ, flatReflection_same, neg_nonneg] using hy'.2⟩
    rw [he x (closedBall_subset_ball hr hx'.1), he y (closedBall_subset_ball hr hy'.1), dist_neg_neg]
    have hpdist := (P.lipschitzWith.dist_le_mul (H (ρ x)) (H (ρ y))).trans
      (mul_le_of_le_one_left dist_nonneg hP)
    exact hpdist.trans (by simpa only [LinearIsometryEquiv.dist_map] using h.dist_le hxρ hyρ)
  rw [two_mul]
  exact holderOnWith_of_flatSplit (flatCoordinateL k) (convex_closedBall (0 : E) r) h hm

end PLaplaceGenus

#print axioms PLaplaceGenus.holderOnWith_iteratedFDeriv_flatOddExtension_of_positive
