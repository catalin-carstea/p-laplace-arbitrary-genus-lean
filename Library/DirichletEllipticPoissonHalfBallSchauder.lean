import DirichletPoissonHalfBallSchauder
import BoundaryEllipticJetReduction
import BilinearJetPrecomp

noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Function Set Metric Matrix
open scoped NNReal Topology

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

/-- The constant-coefficient, real SPD half-ball Schauder estimate for
zero Dirichlet values and arbitrary Hölder forcing.
The two radii show the distortion due to the elliptic linear reduction. -/
theorem exists_holderOnWith_dirichletEllipticPoisson_hessian_flatHalfBall
    (k : Fin 2) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) {lam Lam : ℝ}, A.IsHermitian →
      0 < lam → 0 < Lam →
      (∀ x : E, lam * ‖x‖ ^ 2 ≤ A.toQuadraticForm' x) →
      (∀ x : E, A.toQuadraticForm' x ≤ Lam * ‖x‖ ^ 2) →
      ∀ {r : ℝ} {Mu Mf K : ℝ≥0} {u f : E → ℝ} {d : E → G} {h : E → H}, 0 < r →
        (let U := ball (0 : E) (√Lam * (4 * r))
         let P := flatPositive (flatCoordinateL k) U
         (∀ x ∈ U, x k = 0 → u x = 0) →
         (∀ x ∈ P, |u x| ≤ Mu) →
         (∀ x ∈ P, HasFDerivWithinAt u (d x) P x) →
         (∀ x ∈ P, HasFDerivWithinAt d (h x) P x) →
         (∃ V : ℝ≥0, HolderOnWith V α h P) →
         HolderOnWith K α f P →
         (∀ x ∈ P, |f x| ≤ Mf) →
         (∀ x ∈ P, (∑ i, ∑ j, A i j • h x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
           f x) →
         HolderOnWith
           (((√lam)⁻¹) ^ 2 *
             (C * (r ^ (-(2 + (α : ℝ))) * (Mu + Mf * (2 * r) ^ 2) + K * (√Lam) ^ (α : ℝ))) *
             ((√lam)⁻¹) ^ (α : ℝ)).toNNReal α
           h (flatPositive (flatCoordinateL k) (closedBall 0 (√lam * r)))) := by
  obtain ⟨C, hC, hest⟩ := exists_holderOnWith_dirichletPoisson_hessian_flatHalfBall k hα hα1
  refine ⟨C, hC, ?_⟩
  intro A lam Lam hA hlam hLam hlo hhi r Mu Mf K u f d h hr
  dsimp only
  intro hzero hu hD hH hHC hf hfbd hEq
  obtain ⟨e, c, hc, hcoord, heN, heiN, htrace⟩ :=
    exists_boundaryPreserving_elliptic_jet_reduction k A hA hlam hlo hhi
  let L : E →L[ℝ] E := e
  let Linv : E →L[ℝ] E := e.symm
  let p : G →L[ℝ] G := (ContinuousLinearMap.compL ℝ E E ℝ).flip L
  let U := ball (0 : E) (√Lam * (4 * r))
  let P := flatPositive (flatCoordinateL k) U
  let B := ball (0 : E) (4 * r)
  let Q := flatPositive (flatCoordinateL k) B
  have hBmaps : MapsTo e B U := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    rw [show U = ball 0 (√Lam * (4 * r)) from rfl, mem_ball, dist_zero_right]
    have hs := (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right heN (norm_nonneg x))
    exact hs.trans_lt (mul_lt_mul_of_pos_left hx (Real.sqrt_pos.2 hLam))
  have hQmaps : MapsTo e Q P := fun x hx => ⟨hBmaps hx.1, by
    change 0 ≤ e x k
    rw [hcoord]
    exact mul_nonneg hc.le hx.2⟩
  let un := u ∘ e
  let dn (x : E) := p (d (e x))
  let hn (x : E) := bilinearJetPrecomp L (h (e x))
  let fn := f ∘ e
  have hunzero (x : E) (hx : x ∈ B) (hk : x k = 0) : un x = 0 :=
    hzero _ (hBmaps hx) (by rw [hcoord, hk, mul_zero])
  have hun (x : E) (hx : x ∈ Q) : |un x| ≤ Mu := hu _ (hQmaps hx)
  have hfn (x : E) (hx : x ∈ Q) : |fn x| ≤ Mf := hfbd _ (hQmaps hx)
  have hd_n (x : E) (hx : x ∈ Q) : HasFDerivWithinAt un (dn x) Q x :=
    (hD _ (hQmaps hx)).comp x L.hasFDerivAt.hasFDerivWithinAt hQmaps
  have hh_n (x : E) (hx : x ∈ Q) : HasFDerivWithinAt dn (hn x) Q x :=
    p.hasFDerivAt.comp_hasFDerivWithinAt x
      ((hH _ (hQmaps hx)).comp x L.hasFDerivAt.hasFDerivWithinAt hQmaps)
  have hHn : ∃ V : ℝ≥0, HolderOnWith V α hn Q := by
    obtain ⟨V, hV⟩ := hHC
    exact ⟨_, holderOnWith_bilinearJetPrecomp L hQmaps hV⟩
  let Kn := K * ‖L‖₊ ^ (α : ℝ)
  have hFn : HolderOnWith Kn α fn Q := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    have hdist : dist (L x) (L y) ≤ ‖L‖ * dist x y := L.lipschitzWith.dist_le_mul x y
    calc
      dist (fn x) (fn y) ≤ K * dist (L x) (L y) ^ (α : ℝ) := hf.dist_le (hQmaps hx) (hQmaps hy)
      _ ≤ K * (‖L‖ * dist x y) ^ (α : ℝ) := by gcongr
      _ = (Kn : ℝ) * dist x y ^ (α : ℝ) := by
        rw [Real.mul_rpow (norm_nonneg _) dist_nonneg]
        simp [Kn, mul_assoc]
  have hnEq (x : E) (hx : x ∈ Q) :
      (∑ i : Fin 2, hn x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) = fn x := by
    change _ = f (e x)
    simp only [hn, bilinearJetPrecomp_apply]
    change (∑ i, h (e x) (e (EuclideanSpace.single i 1)) (e (EuclideanSpace.single i 1))) = _
    rw [htrace]
    exact hEq _ (hQmaps hx)
  have hh_small := hest hr hunzero hun hd_n hh_n hHn hFn hfn hnEq
  let Qsmall := flatPositive (flatCoordinateL k) (closedBall 0 r)
  let Psmall := flatPositive (flatCoordinateL k) (closedBall 0 (√lam * r))
  have hback : MapsTo Linv Psmall Qsmall := by
    intro x hx
    have hb : ‖x‖ ≤ √lam * r := by simpa only [mem_closedBall, dist_zero_right] using hx.1
    have hsqrt := Real.sqrt_pos.2 hlam
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      calc
        ‖Linv x‖ ≤ ‖Linv‖ * ‖x‖ := Linv.le_opNorm x
        _ ≤ (√lam)⁻¹ * (√lam * r) :=
          mul_le_mul heiN hb (norm_nonneg _) (inv_nonneg.mpr hsqrt.le)
        _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hsqrt.ne', one_mul]
    · change 0 ≤ e.symm x k
      have hk : 0 ≤ x k := hx.2
      have hp : 0 ≤ e (e.symm x) k := by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hk
      rw [hcoord] at hp
      exact nonneg_of_mul_nonneg_right (mul_comm c _ ▸ hp) hc
  have htrans := holderOnWith_bilinearJetPrecomp Linv hback hh_small
  have hbackEq : (fun x => bilinearJetPrecomp Linv (hn (Linv x))) = h := by
    funext x
    ext a b
    simp [hn, L, Linv]
  rw [hbackEq] at htrans
  refine htrans.mono_const ?_
  apply NNReal.coe_le_coe.mp
  push_cast
  rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (sq_nonneg _)
    (mul_nonneg hC (by positivity))) (Real.rpow_nonneg (by positivity) _)),
    Real.coe_toNNReal _ (mul_nonneg hC (by positivity))]
  dsimp only [Kn]
  push_cast
  gcongr

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holderOnWith_dirichletEllipticPoisson_hessian_flatHalfBall
