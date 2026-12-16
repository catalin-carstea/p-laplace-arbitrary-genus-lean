import DirichletVariableHalfBallSchauder

noncomputable section

set_option maxHeartbeats 2100000

open Function Set Metric Matrix
open scoped NNReal Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

/-- The variable-coefficient half-ball estimate translated to a point on the flat face. -/
theorem exists_holderOnWith_dirichletVariable_hessian_flatHalfBall_center
    (k : Fin 2) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {lam Lam r : ℝ}, 0 < lam → 0 < Lam → 0 < r →
      ∀ (x₀ : E), x₀ k = 0 →
      ∀ {a : E → Matrix (Fin 2) (Fin 2) ℝ}
        {Mu Mf Kf Ka MH KH : ℝ≥0} {u f : E → ℝ} {d : E → G} {h : E → H},
      (let R := √Lam * (4 * r)
       let U := ball x₀ R
       let P := flatPositive (flatCoordinateL k) U
       let δ := Ka * R.toNNReal ^ (α : ℝ)
       let Mg := Mf + 4 * δ * MH
       let Kg := Kf + 4 * (δ * KH + Ka * MH)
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
       HolderOnWith Kf α f P →
       (∀ x ∈ P, |f x| ≤ Mf) →
       (∀ x ∈ P, contractEllipticJet (a x) (h x) = f x) →
       HolderOnWith
         (((√lam)⁻¹) ^ 2 *
           (C * (r ^ (-(2 + (α : ℝ))) * (Mu + Mg * (2 * r) ^ 2) +
             Kg * (√Lam) ^ (α : ℝ))) *
           ((√lam)⁻¹) ^ (α : ℝ)).toNNReal α
         h (flatPositive (flatCoordinateL k) (closedBall x₀ (√lam * r)))) := by
  obtain ⟨C, hC, hest⟩ := exists_holderOnWith_dirichletVariable_hessian_flatHalfBall k hα hα1
  refine ⟨C, hC, ?_⟩
  intro lam Lam r hlam hLam hr x₀ hx₀ a Mu Mf Kf Ka MH KH u f d h
  dsimp only
  intro hHerm hlo hhi hA hu0 hu hD hH hKH hMH hF hMf hEq
  let R := √Lam * (4 * r)
  let B := ball (0 : E) R
  let Q := flatPositive (flatCoordinateL k) B
  let s (x : E) := x + x₀
  have hs (x : E) : s x k = x k := by simp [s, hx₀]
  have hi : Isometry s := isometry_add_right x₀
  have hB (x : E) (hx : x ∈ B) : s x ∈ ball x₀ R := by
    have h := hi.dist_eq x 0
    rw [mem_ball] at hx ⊢
    simpa only [s, zero_add] using h.le.trans_lt hx
  have hQ : MapsTo s Q (flatPositive (flatCoordinateL k) (ball x₀ R)) := by
    intro x hx
    exact ⟨hB x hx.1, by change 0 ≤ s x k; rw [hs]; exact hx.2⟩
  let us := u ∘ s
  let ds := d ∘ s
  let hxs := h ∘ s
  let fs := f ∘ s
  let as := a ∘ s
  have hsD (x : E) : HasFDerivAt s (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).add_const x₀
  have huS (x : E) (hx : x ∈ B) (hk : x k = 0) : us x = 0 :=
    hu0 (s x) (hB x hx) ((hs x).trans hk)
  have hDS (x : E) (hx : x ∈ Q) : HasFDerivWithinAt us (ds x) Q x := by
    have hd := (hD (s x) (hQ hx)).comp x (hsD x).hasFDerivWithinAt hQ
    rw [ContinuousLinearMap.comp_id] at hd
    exact hd
  have hHS (x : E) (hx : x ∈ Q) : HasFDerivWithinAt ds (hxs x) Q x := by
    have hh := (hH (s x) (hQ hx)).comp x (hsD x).hasFDerivWithinAt hQ
    rw [ContinuousLinearMap.comp_id] at hh
    exact hh
  have hAS (i j : Fin 2) : HolderOnWith Ka α (fun x => as x i j) Q := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    simpa only [hi.dist_eq, as, Function.comp_apply] using (hA i j).dist_le (hQ hx) (hQ hy)
  have hKS : HolderOnWith KH α hxs Q := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    simpa only [hi.dist_eq, hxs, Function.comp_apply] using hKH.dist_le (hQ hx) (hQ hy)
  have hFS : HolderOnWith Kf α fs Q := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    simpa only [hi.dist_eq, fs, Function.comp_apply] using hF.dist_le (hQ hx) (hQ hy)
  have hHermS : (as 0).IsHermitian := by simpa only [as, Function.comp_apply, s, zero_add] using hHerm
  have hloS : ∀ x : E, lam * ‖x‖ ^ 2 ≤ (as 0).toQuadraticForm' x := by
    simpa only [as, Function.comp_apply, s, zero_add] using hlo
  have hhiS : ∀ x : E, (as 0).toQuadraticForm' x ≤ Lam * ‖x‖ ^ 2 := by
    simpa only [as, Function.comp_apply, s, zero_add] using hhi
  have hloc := hest hlam hLam hr hHermS hloS hhiS hAS huS
    (fun x hx => hu (s x) (hQ hx)) hDS hHS hKS (fun x hx => hMH (s x) (hQ hx)) hFS
    (fun x hx => hMf (s x) (hQ hx)) (fun x hx => hEq (s x) (hQ hx))
  have hback (x : E) (hx : x ∈ flatPositive (flatCoordinateL k) (closedBall x₀ (√lam * r))) :
      x - x₀ ∈ flatPositive (flatCoordinateL k) (closedBall 0 (√lam * r)) := by
    refine ⟨?_, ?_⟩
    · have he := hi.dist_eq (x - x₀) 0
      have hxball := mem_closedBall.mp hx.1
      rw [mem_closedBall]
      have he' : dist x x₀ = dist (x - x₀) 0 := by
        simpa only [s, sub_add_cancel, zero_add] using he
      exact he'.ge.trans hxball
    · change 0 ≤ (x - x₀) k
      simpa only [PiLp.sub_apply, hx₀, sub_zero] using (show 0 ≤ x k from hx.2)
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  have hsx : s (x - x₀) = x := sub_add_cancel _ _
  have hsy : s (y - x₀) = y := sub_add_cancel _ _
  have hdxy : dist (x - x₀) (y - x₀) = dist x y := by
    simpa only [hsx, hsy] using (hi.dist_eq (x - x₀) (y - x₀)).symm
  simpa only [hxs, Function.comp_apply, hsx, hsy, hdxy] using hloc.dist_le (hback x hx) (hback y hy)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holderOnWith_dirichletVariable_hessian_flatHalfBall_center
