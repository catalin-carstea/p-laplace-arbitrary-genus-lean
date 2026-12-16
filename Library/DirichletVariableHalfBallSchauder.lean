import EllipticCoefficientFreeze

noncomputable section

set_option maxHeartbeats 2100000

open Function Set Metric Matrix
open scoped NNReal Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

private theorem holderOnWith_add_real {α K L : ℝ≥0} {f g : E → ℝ} {s : Set E}
    (hf : HolderOnWith K α f s) (hg : HolderOnWith L α g s) :
    HolderOnWith (K + L) α (fun x => f x + g x) s := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  calc
    dist (f x + g x) (f y + g y) ≤ dist (f x) (f y) + dist (g x) (g y) :=
      dist_add_add_le _ _ _ _
    _ ≤ K * dist x y ^ (α : ℝ) + L * dist x y ^ (α : ℝ) :=
      add_le_add (hf.dist_le hx hy) (hg.dist_le hx hy)
    _ = _ := by push_cast; ring

/-- A quantitative boundary localization for variable principal coefficients.
The estimate makes the coefficient of the outer Hessian Hölder seminorm
proportional to the α-power of the patch radius. The remaining Hessian
term uses only the continuous sup norm. -/
theorem exists_holderOnWith_dirichletVariable_hessian_flatHalfBall
    (k : Fin 2) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {lam Lam r : ℝ}, 0 < lam → 0 < Lam → 0 < r →
      ∀ {a : E → Matrix (Fin 2) (Fin 2) ℝ}
        {Mu Mf Kf Ka MH KH : ℝ≥0} {u f : E → ℝ} {d : E → G} {h : E → H},
      (let R := √Lam * (4 * r)
       let U := ball (0 : E) R
       let P := flatPositive (flatCoordinateL k) U
       let δ := Ka * R.toNNReal ^ (α : ℝ)
       let Mg := Mf + 4 * δ * MH
       let Kg := Kf + 4 * (δ * KH + Ka * MH)
       (a 0).IsHermitian →
       (∀ x : E, lam * ‖x‖ ^ 2 ≤ (a 0).toQuadraticForm' x) →
       (∀ x : E, (a 0).toQuadraticForm' x ≤ Lam * ‖x‖ ^ 2) →
       (∀ i j, HolderOnWith Ka α (fun x => a x i j) P) →
       (∀ x ∈ U, x k = 0 → u x = 0) →
       (∀ x ∈ P, |u x| ≤ Mu) →
       (∀ x ∈ P, HasFDerivWithinAt u (d x) P x) →
       (∀ x ∈ P, HasFDerivWithinAt d (h x) P x) →
       HolderOnWith KH α h P →
       (∀ x ∈ P, ‖h x‖ ≤ MH) →
       HolderOnWith Kf α f P →
       (∀ x ∈ P, |f x| ≤ Mf) →
       (∀ x ∈ P, contractEllipticJet (a x) (h x) = f x) →
       HolderOnWith
         (((√lam)⁻¹) ^ 2 *
           (C * (r ^ (-(2 + (α : ℝ))) * (Mu + Mg * (2 * r) ^ 2) +
             Kg * (√Lam) ^ (α : ℝ))) *
           ((√lam)⁻¹) ^ (α : ℝ)).toNNReal α
         h (flatPositive (flatCoordinateL k) (closedBall 0 (√lam * r)))) := by
  obtain ⟨C, hC, hest⟩ :=
    exists_holderOnWith_dirichletEllipticPoisson_hessian_flatHalfBall k hα hα1
  refine ⟨C, hC, ?_⟩
  intro lam Lam r hlam hLam hr a Mu Mf Kf Ka MH KH u f d h
  dsimp only
  intro hHerm hlo hhi hA hu0 hu hD hH hKH hMH hF hMf hEq
  let R := √Lam * (4 * r)
  let P := flatPositive (flatCoordinateL k) (ball 0 R)
  let δ := Ka * R.toNNReal ^ (α : ℝ)
  let e (x : E) := contractEllipticJet (a 0 - a x) (h x)
  let g (x : E) := f x + e x
  have hR : 0 < R := mul_pos (Real.sqrt_pos.2 hLam) (by positivity)
  have hz : (0 : E) ∈ P := ⟨by simpa only [mem_ball, dist_self] using hR, by simp⟩
  have hs (x : E) (hx : x ∈ P) : dist x (0 : E) ≤ R.toNNReal := by
    rw [Real.coe_toNNReal _ hR.le]
    exact (mem_ball.mp hx.1).le
  obtain ⟨hEB, hEF⟩ := ellipticJet_frozen_error_bounds hz hs hA hKH hMH
  have hg : HolderOnWith (Kf + 4 * (δ * KH + Ka * MH)) α g P :=
    holderOnWith_add_real hF hEF
  have hgM (x : E) (hx : x ∈ P) : |g x| ≤ (Mf + 4 * δ * MH : ℝ≥0) := by
    exact (abs_add_le _ _).trans (by push_cast; exact add_le_add (hMf x hx) (hEB x hx))
  have hgEq (x : E) (hx : x ∈ P) :
      (∑ i, ∑ j, a 0 i j • h x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = g x := by
    change contractEllipticJet (a 0) (h x) = f x + e x
    rw [← hEq x hx]
    simp only [e, contractEllipticJet, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  exact hest (a 0) hHerm hlam hLam hlo hhi hr hu0 hu hD hH ⟨KH, hKH⟩ hg hgM hgEq

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holderOnWith_dirichletVariable_hessian_flatHalfBall
