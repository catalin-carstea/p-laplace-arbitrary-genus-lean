import EllipticCoefficientFreeze
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

noncomputable section

set_option maxHeartbeats 1600000

open Filter Function Set Metric TauCeti TauCeti.PDE
open scoped NNReal ContDiff Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

private theorem contDiffOn_of_jet_readings {U : Set E} (hU : IsOpen U)
    {u : E → ℝ} {d : E → G} {h : E → H}
    (hD : ∀ x ∈ U, HasFDerivAt u (d x) x)
    (hH : ∀ x ∈ U, HasFDerivAt d (h x) x)
    (hC : ContinuousOn h U) :
    ContDiffOn ℝ 2 u U ∧ EqOn (fderiv ℝ (fderiv ℝ u)) h U := by
  have hreadD : EqOn (fderiv ℝ u) d U := fun x hx => (hD x hx).fderiv
  have hreadH : EqOn (fderiv ℝ d) h U := fun x hx => (hH x hx).fderiv
  have hdcont : ContDiffOn ℝ (0 + 1) d U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨fun x hx => (hH x hx).differentiableAt.differentiableWithinAt, by simp,
        (contDiffOn_zero.mpr hC).congr hreadH⟩
  have hucont : ContDiffOn ℝ ((0 + 1) + 1) u U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt, by simp, hdcont.congr hreadD⟩
  refine ⟨hucont, ?_⟩
  intro x hx
  have he : fderiv ℝ u =ᶠ[𝓝 x] d :=
    (hU.eventually_mem hx).mono fun y hy => hreadD hy
  rw [he.fderiv_eq (𝕜 := ℝ)]
  exact hreadH hx

/-- Interior scaled Schauder for an actual first and second jet, on the
same bilinear coordinate contraction used by the boundary estimates. -/
theorem exists_holderOnWith_hessian_ball_of_actualJets
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : E → Matrix (Fin 2) (Fin 2) ℝ} {x₀ : E} {r : ℝ}
        {Ka Mu K : ℝ≥0} {u f : E → ℝ} {d : E → G} {h : E → H}, 0 < r →
      (let U := ball x₀ (2 * r)
       UniformlyEllipticOn U a lam Lam →
       (∀ i j, HolderOnWith Ka α (fun x => a x i j) U) →
       Ka * r ^ (α : ℝ) ≤ M →
       (∀ x ∈ U, |u x| ≤ Mu) →
       (∀ x ∈ U, HasFDerivWithinAt u (d x) U x) →
       (∀ x ∈ U, HasFDerivWithinAt d (h x) U x) →
       (∃ V : ℝ≥0, HolderOnWith V α h U) →
       HolderOnWith K α f U →
       (∀ x ∈ U, contractEllipticJet (a x) (h x) = f x) →
       HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal α
         h (closedBall x₀ r)) := by
  obtain ⟨C, hC, hest⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := 1) hα hα1 lam Lam M
  refine ⟨C, hC, ?_⟩
  intro a x₀ r Ka Mu K u f d h hr
  dsimp only
  intro hEll hKa hM hMu hD hH hHH hF hEq
  let U := ball x₀ (2 * r)
  obtain ⟨V, hV⟩ := hHH
  obtain ⟨huc, hread⟩ :=
    contDiffOn_of_jet_readings isOpen_ball
      (fun x hx => (hD x hx).hasFDerivAt (isOpen_ball.mem_nhds hx))
      (fun x hx => (hH x hx).hasFDerivAt (isOpen_ball.mem_nhds hx))
      (hV.continuousOn hα)
  have hV' (ρ : ℝ) (hρ : ρ < 2 * r) :
      ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ) := by
    refine ⟨V, (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).1 ?_⟩
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    rw [hread (closedBall_subset_ball hρ hx), hread (closedBall_subset_ball hρ hy)]
    exact hV.dist_le (closedBall_subset_ball hρ hx) (closedBall_subset_ball hρ hy)
  have hLu : HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) U := by
    have he (x : E) (hx : x ∈ U) :
        (∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) = f x := by
      rw [hread hx]
      exact hEq x hx
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    rw [he x hx, he y hy]
    exact hF.dist_le hx hy
  have hs := (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).2
    (hest hr hEll hKa hM huc hMu hV' hLu)
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  have hrr : r < 2 * r := by linarith
  rw [← hread (closedBall_subset_ball hrr hx), ← hread (closedBall_subset_ball hrr hy)]
  exact hs.dist_le hx hy

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holderOnWith_hessian_ball_of_actualJets
