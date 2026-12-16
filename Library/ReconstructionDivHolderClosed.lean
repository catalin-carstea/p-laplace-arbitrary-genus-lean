import ReconstructionDivHolderReflect
import ReconstructionStreamHolderBridge

/-!
# The flat divergence `C^α` premise: proof

The interior premise `ReconstructionDivHolderInteriorPremise` follows from the proved interior
De Giorgi–Nash estimate with a divergence-form right-hand side,
`reconstructionDeGiorgiDivergencePremise_holds` (`ReconstructionStreamHolderBridge`), applied on
`Ω = B(x₀, 7ρ/8)` (where the gradient is bounded, so `w` is Lipschitz) with `K = B̄(x₀, ρ/2)` and
`R = ρ/4`; the exponent is normalised to `min α 1`. With the reductions of
`ReconstructionDivHolderData`, `ReconstructionDivHolderCover` and `ReconstructionDivHolderReflect`
this proves `ReconstructionFlatDivergenceHolderPremise`
(`reconstructionFlatDivergenceHolderPremise_holds`).
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

/-- **The interior premise**, from the proved interior De Giorgi–Nash estimate. -/
theorem reconstructionDivHolderInteriorPremise_holds : ReconstructionDivHolderInteriorPremise := by
  intro lam Lam ρ hlam hρ
  obtain ⟨α, hα, C, hC⟩ := reconstructionDeGiorgiDivergencePremise_holds lam Lam (ρ / 4) hlam
    (by positivity)
  set α' : ℝ≥0 := min α 1
  have hα' : 0 < α' := lt_min hα one_pos
  have hαα : α' ≤ α := min_le_left _ _
  set D : ℝ := ρ ^ ((α : ℝ) - α')
  have hD : 0 ≤ D := Real.rpow_nonneg hρ.le _
  refine ⟨α', hα', min_le_right _ _, max C 0 * D, ?_⟩
  intro x₀ a f g w M hell habd ham hfm hfb hwb hwd hgc hweak
  set Ω : Set ChartPlane := ball x₀ (7 * ρ / 8)
  have hΩ : Ω ⊆ ball x₀ ρ := ball_subset_ball (by linarith)
  have hΩc : closedBall x₀ (7 * ρ / 8) ⊆ ball x₀ ρ := closedBall_subset_ball (by linarith)
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ (7 * ρ / 8)).exists_bound_of_continuousOn
    (hgc.mono hΩc)
  have hfd : ∀ q ∈ Ω, HasFDerivAt w (rbLin (g q)) q := fun q hq =>
    rsh_hasFDerivAt_of_chart (hwd q (hΩ hq))
  have hLip : LipschitzOnWith ⟨‖rbLin‖ * max B 0, by positivity⟩ w Ω := by
    refine (convex_ball x₀ _).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun q hq => (hfd q hq).hasFDerivWithinAt) fun q hq => ?_
    refine NNReal.coe_le_coe.1 ?_
    simp only [coe_nnNorm]
    exact (rbLin.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hB q (ball_subset_closedBall hq)).trans (le_max_left _ _)) (norm_nonneg _))
  have hth : cthickening (ρ / 4) (closedBall x₀ (ρ / 2)) ⊆ Ω := by
    rw [cthickening_closedBall (by positivity) (by positivity)]
    exact closedBall_subset_ball (by linarith)
  have hcd : ∀ q ∈ Ω, chartDifferential w q = g q := fun q hq => (hwd q (hΩ hq)).2
  have hH := hC Ω (closedBall x₀ (ρ / 2)) a f w M isOpen_ball hth
    (ham.mono_measure (Measure.restrict_mono hΩ le_rfl))
    (hfm.mono_measure (Measure.restrict_mono hΩ le_rfl))
    (fun q hq => hell q (hΩ hq)) (fun q hq => habd q (hΩ hq)) (fun q hq => hfb q (hΩ hq))
    ⟨_, hLip⟩ (fun q hq => hwb q (hΩ hq)) (fun χ hχ _ hχs => by
      have h0 := hweak χ hχ (hχs.trans hΩ)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun q hq => by
        simp [fderiv_of_notMem_tsupport ℝ fun h' => hq (hχs h')]] at h0
      rw [← h0]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun q hq => ?_
      simp only [hcd q hq])
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have h := hH.dist_le hx hy
  have hd : dist x y ≤ ρ := by
    have h1 : dist x x₀ ≤ ρ / 2 := hx
    have h2 : dist y x₀ ≤ ρ / 2 := hy
    have := dist_triangle_right x y x₀
    linarith
  have hsplit : dist x y ^ (α : ℝ) = dist x y ^ (α' : ℝ) * dist x y ^ ((α : ℝ) - α') := by
    rw [← Real.rpow_add_of_nonneg dist_nonneg α'.coe_nonneg
      (sub_nonneg.2 (by exact_mod_cast hαα))]
    congr 1; ring
  have hpow : dist x y ^ ((α : ℝ) - α') ≤ D :=
    Real.rpow_le_rpow dist_nonneg hd (sub_nonneg.2 (by exact_mod_cast hαα))
  have hCM : ((C * M).toNNReal : ℝ) ≤ max C 0 * M := by
    rw [Real.coe_toNNReal']
    exact max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) M.coe_nonneg) (by positivity)
  have hp0 : 0 ≤ dist x y ^ (α' : ℝ) := Real.rpow_nonneg dist_nonneg _
  rw [Real.coe_toNNReal _ (by positivity)]
  calc dist (w x) (w y) ≤ ((C * M).toNNReal : ℝ) * dist x y ^ (α : ℝ) := h
    _ ≤ max C 0 * M * (dist x y ^ (α' : ℝ) * D) := by
        rw [hsplit]
        exact mul_le_mul hCM (mul_le_mul_of_nonneg_left hpow hp0)
          (by positivity) (by positivity)
    _ = max C 0 * D * M * dist x y ^ (α' : ℝ) := by ring

/-- **`ReconstructionFlatDivergenceHolderPremise` holds.** -/
theorem reconstructionFlatDivergenceHolderPremise_holds :
    ReconstructionFlatDivergenceHolderPremise :=
  reconstructionFlatDivergenceHolderPremise_of_interior reconstructionDivHolderInteriorPremise_holds

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionDivHolderInteriorPremise_holds
#print axioms PLaplaceGenus.reconstructionFlatDivergenceHolderPremise_holds
