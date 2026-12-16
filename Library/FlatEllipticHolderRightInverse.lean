import FlatDirichletHolderRightInverse
import BoundaryConstantEllipticReduction
import BilinearJetPrecomp

noncomputable section

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 190000

open Function Filter Set Metric Matrix InnerProductSpace Laplacian TauCeti
open scoped ContDiff NNReal Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] D

/-- The local flat Dirichlet right inverse for a real symmetric strictly elliptic
constant principal matrix, with arbitrary Hölder forcing. -/
theorem exists_flatDirichlet_elliptic_holder_solution
    (k : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hlo : ∀ x : E, lam * ‖x‖ ^ 2 ≤ A.toQuadraticForm' x)
    (hhi : ∀ x : E, A.toQuadraticForm' x ≤ Lam * ‖x‖ ^ 2)
    {α K M : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {r : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf : HolderOnWith K α f (flatPositive (flatCoordinateL k) (ball 0 (√Lam * (4 * r)))))
    (hM : ∀ x ∈ flatPositive (flatCoordinateL k) (ball 0 (√Lam * (4 * r))), ‖f x‖ ≤ M) :
    ∃ u : E → ℝ, ContDiffOn ℝ 2 u (ball 0 (√lam * r)) ∧
      (∃ L : ℝ≥0, HolderOnWith L α (fderiv ℝ (fderiv ℝ u)) (ball 0 (√lam * r))) ∧
      EqOn (fun x => ∑ i, ∑ j, A i j •
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        f (flatPositive (flatCoordinateL k) (ball 0 (√lam * r))) ∧
      EqOn u 0 ({x : E | x k = 0} ∩ closedBall 0 (√lam * r)) := by
  obtain ⟨e, c, hc, hcoord, heN, heiN, htrace⟩ :=
    exists_boundaryPreserving_laplacian_reduction k A hA hlam hlo hhi
  let L : E →L[ℝ] E := e
  let Linv : E →L[ℝ] E := e.symm
  let B := ball (0 : E) (4 * r)
  let Q := flatPositive (flatCoordinateL k) B
  let U := ball (0 : E) (√Lam * (4 * r))
  let P := flatPositive (flatCoordinateL k) U
  have hBmaps : MapsTo e B U := by
    intro x hx
    have hxN : ‖x‖ < 4 * r := by simpa only [B, mem_ball, dist_zero_right] using hx
    apply mem_ball_zero_iff.mpr
    have hs := (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right heN (norm_nonneg x))
    exact hs.trans_lt (mul_lt_mul_of_pos_left hxN (Real.sqrt_pos.2 hLam))
  have hQmaps : MapsTo e Q P := fun x hx => ⟨hBmaps hx.1, by
    change 0 ≤ e x k
    rw [hcoord]
    exact mul_nonneg hc.le hx.2⟩
  let fn := f ∘ e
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
  obtain ⟨v, hv, ⟨Hc, hHv⟩, hvΔ, hv0⟩ :=
    exists_flatDirichlet_holder_solution k hα hα1 hr hFn (fun x hx => hM _ (hQmaps hx))
  let S := ball (0 : E) (√lam * r)
  let T := ball (0 : E) r
  have hbackN (x : E) : ‖Linv x‖ ≤ (√lam)⁻¹ * ‖x‖ :=
    (Linv.le_opNorm x).trans (mul_le_mul_of_nonneg_right heiN (norm_nonneg _))
  have hsqrt := Real.sqrt_pos.2 hlam
  have hscale : (√lam)⁻¹ * (√lam * r) = r := by
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt.ne', one_mul]
  have hback : MapsTo Linv S T := by
    intro x hx
    have hN : ‖x‖ < √lam * r := by simpa only [S, mem_ball, dist_zero_right] using hx
    apply (mem_ball_zero_iff).mpr
    exact (hbackN x).trans_lt ((mul_lt_mul_of_pos_left hN (inv_pos.mpr hsqrt)).trans_eq hscale)
  have hbackClosed : MapsTo Linv (closedBall (0 : E) (√lam * r)) (closedBall 0 r) := by
    intro x hx
    have hN := mem_closedBall_zero_iff.mp hx
    apply mem_closedBall_zero_iff.mpr
    exact (hbackN x).trans ((mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hsqrt.le)).trans_eq hscale)
  have hbackCoord (x : E) : x k = c * e.symm x k := by simpa using hcoord (e.symm x)
  let u := v ∘ e.symm
  have hu : ContDiffOn ℝ 2 u S := hv.comp Linv.contDiff.contDiffOn hback
  let p : D →L[ℝ] D := (ContinuousLinearMap.compL ℝ E E ℝ).flip Linv
  have hD (x : E) (hx : x ∈ S) : fderiv ℝ u x = p (fderiv ℝ v (Linv x)) := by
    have hh := (hv.contDiffAt (isOpen_ball.mem_nhds (hback hx))).differentiableAt (by norm_num)
    exact (hh.hasFDerivAt.comp x Linv.hasFDerivAt).fderiv
  have hH : EqOn (fderiv ℝ (fderiv ℝ u))
      (fun x => bilinearJetPrecomp Linv (fderiv ℝ (fderiv ℝ v) (Linv x))) S := by
    intro x hx
    have he : fderiv ℝ u =ᶠ[𝓝 x] p ∘ fderiv ℝ v ∘ Linv :=
      (isOpen_ball.eventually_mem hx).mono fun y hy => hD y hy
    rw [he.fderiv_eq (𝕜 := ℝ)]
    have hh := (hv.contDiffAt (isOpen_ball.mem_nhds (hback hx))).hasFDerivAt_fderiv le_rfl
    have ht := (p.hasFDerivAt (x := fderiv ℝ v (Linv x))).comp x (hh.comp x Linv.hasFDerivAt)
    exact ht.fderiv
  have hh := holderOnWith_bilinearJetPrecomp Linv hback hHv
  refine ⟨u, hu, ⟨‖Linv‖₊ ^ 2 * Hc * ‖Linv‖₊ ^ (α : ℝ), ?_⟩, ?_, ?_⟩
  · apply HolderOnWith.of_dist_le
    intro x hx y hy
    rw [hH hx, hH hy]
    exact hh.dist_le hx hy
  · intro x hx
    have hx1 : x ∈ S := hx.1
    have hxk : 0 ≤ x k := hx.2
    have hb : Linv x ∈ flatPositive (flatCoordinateL k) T := by
      refine ⟨hback hx1, ?_⟩
      change 0 ≤ e.symm x k
      rw [hbackCoord] at hxk
      exact nonneg_of_mul_nonneg_right (mul_comm c _ ▸ hxk) hc
    have hUE : u ∘ e = v := by
      funext y
      simp [u]
    have hb' : e.symm x ∈ flatPositive (flatCoordinateL k) (ball 0 r) := hb
    have h := htrace u (e.symm x)
    rw [hUE, hvΔ hb'] at h
    simpa only [fn, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using h.symm
  · intro x hx
    have hxk : x k = 0 := hx.1
    rw [hbackCoord] at hxk
    have hh : e.symm x k = 0 := (mul_eq_zero.mp hxk).resolve_left hc.ne'
    exact hv0 ⟨hh, hbackClosed hx.2⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_flatDirichlet_elliptic_holder_solution
