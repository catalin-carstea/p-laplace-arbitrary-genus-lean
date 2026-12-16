import DirichletVariableHalfBallSchauderCenter
import JetSchauderFirstOrder

noncomputable section

set_option maxHeartbeats 2100000

open Function Set Metric Matrix
open scoped NNReal Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

/-- The flat Dirichlet estimate including a Hölder first-order drift. -/
theorem exists_holderOnWith_dirichletDrift_hessian_flatHalfBall
    (k : Fin 2) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {lam Lam r : ℝ}, 0 < lam → 0 < Lam → 0 < r →
      ∀ (x₀ : E), x₀ k = 0 →
      ∀ {a : E → Matrix (Fin 2) (Fin 2) ℝ}
        {Mu Mf Kf Ka MH KH MD MB KB : ℝ≥0} {u f : E → ℝ} {d : E → G} {h : E → H} {b : E → E},
      (let R := √Lam * (4 * r)
       let U := ball x₀ R
       let P := flatPositive (flatCoordinateL k) U
       let δ := Ka * R.toNNReal ^ (α : ℝ)
       let Mg := Mf + MD * MB + 4 * δ * MH
       let Kg := Kf + (MH * (2 * R).toNNReal ^ (1 - (α : ℝ)) * MB + MD * KB) +
         4 * (δ * KH + Ka * MH)
       (a x₀).IsHermitian →
       (∀ x : E, lam * ‖x‖ ^ 2 ≤ (a x₀).toQuadraticForm' x) →
       (∀ x : E, (a x₀).toQuadraticForm' x ≤ Lam * ‖x‖ ^ 2) →
       (∀ i j, HolderOnWith Ka α (fun x => a x i j) P) →
       (∀ x ∈ U, x k = 0 → u x = 0) →
       (∀ x ∈ P, |u x| ≤ Mu) →
       (∀ x ∈ P, HasFDerivWithinAt u (d x) P x) →
       (∀ x ∈ P, HasFDerivWithinAt d (h x) P x) →
       HolderOnWith KH α h P →
       (∀ x ∈ P, ‖h x‖ ≤ MH) →
       (∀ x ∈ P, ‖d x‖ ≤ MD) →
       HolderOnWith KB α b P →
       (∀ x ∈ P, ‖b x‖ ≤ MB) →
       HolderOnWith Kf α f P →
       (∀ x ∈ P, |f x| ≤ Mf) →
       (∀ x ∈ P, contractEllipticJet (a x) (h x) + d x (b x) = f x) →
       HolderOnWith
         (((√lam)⁻¹) ^ 2 *
           (C * (r ^ (-(2 + (α : ℝ))) * (Mu + Mg * (2 * r) ^ 2) +
             Kg * (√Lam) ^ (α : ℝ))) *
           ((√lam)⁻¹) ^ (α : ℝ)).toNNReal α
         h (flatPositive (flatCoordinateL k) (closedBall x₀ (√lam * r)))) := by
  obtain ⟨C, hC, hest⟩ := exists_holderOnWith_dirichletVariable_hessian_flatHalfBall_center k hα hα1
  refine ⟨C, hC, ?_⟩
  intro lam Lam r hlam hLam hr x₀ hx₀ a Mu Mf Kf Ka MH KH MD MB KB u f d h b
  dsimp only
  intro hHerm hlo hhi hA hu0 hu hD hH hKH hMH hMD hKB hMB hF hMf hEq
  let R := √Lam * (4 * r)
  let B := ball x₀ R
  let P := flatPositive (flatCoordinateL k) B
  let L (x : E) := d x (b x)
  let F (x : E) := f x - L x
  have hR : 0 < R := mul_pos (Real.sqrt_pos.2 hLam) (by positivity)
  have hconv : Convex ℝ P := by
    exact (convex_ball _ _).inter (convex_halfSpace_ge (flatCoordinateL k).toLinearMap.isLinear 0)
  have hdiam (x : E) (hx : x ∈ P) (y : E) (hy : y ∈ P) : dist x y ≤ (2 * R).toNNReal := by
    have hx' : dist x x₀ < R := mem_ball.mp hx.1
    have hy' : dist y x₀ < R := mem_ball.mp hy.1
    rw [Real.coe_toNNReal _ (by positivity)]
    exact (dist_triangle_right x y x₀).trans (by linarith)
  obtain ⟨hLsup, hLhol⟩ := jetFirstOrder_bounds_on_convex hconv hα1.le hdiam hKB hMB hH hMD hMH
  have hFsup (x : E) (hx : x ∈ P) : |F x| ≤ (Mf + MD * MB : ℝ≥0) := by
    exact (abs_sub _ _).trans (by push_cast; exact add_le_add (hMf x hx) (hLsup x hx))
  have hFhol : HolderOnWith
      (Kf + (MH * (2 * R).toNNReal ^ (1 - (α : ℝ)) * MB + MD * KB)) α F P := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    calc
      dist (F x) (F y) ≤ dist (f x) (f y) + dist (L x) (L y) := by
        simpa only [F, sub_eq_add_neg, dist_neg_neg] using dist_add_add_le (f x) (-L x) (f y) (-L y)
      _ ≤ _ := by
        push_cast
        rw [add_mul]
        exact add_le_add (hF.dist_le hx hy) (hLhol.dist_le hx hy)
  have hFEq (x : E) (hx : x ∈ P) : contractEllipticJet (a x) (h x) = F x :=
    eq_sub_of_add_eq (hEq x hx)
  exact hest hlam hLam hr x₀ hx₀ hHerm hlo hhi hA hu0 hu hD hH hKH hMH hFhol hFsup hFEq

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holderOnWith_dirichletDrift_hessian_flatHalfBall
