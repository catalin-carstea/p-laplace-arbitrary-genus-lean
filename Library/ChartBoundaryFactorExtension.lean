import WeightedChartFluxFactorBounds
import TauCeti.Analysis.Normed.Module.Ball.Retraction

open Filter Set Function Metric Matrix TauCeti
open scoped ContDiff Topology NNReal Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-- Extend the chart flux factor from a smaller closed ball as a bounded
uniformly invertible Lipschitz field on the whole plane by radial retraction. -/
theorem exists_chart_boundary_fluxFactor_extension
    {z : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {W : Set E} (hW : IsOpen W) (hRW : closedBall z R ⊆ W)
    {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A W) (hpos : ∀ x ∈ W, (A x).PosDef) :
    ∃ (L : E → E →L[ℝ] E) (m M Λ : ℝ), Continuous L ∧ 0 < m ∧ 0 ≤ M ∧ 0 ≤ Λ ∧
      (∀ x ∈ closedBall z r, L x = pChartFluxFactor (A x)) ∧
      (∀ x, ‖L x‖ ≤ M ∧ ∀ v : E, m * ‖v‖ ≤ ‖L x v‖) ∧
      (∀ x y, ‖L y - L x‖ ≤ Λ * ‖y - x‖) := by
  let K := closedBall z r
  have hKW : K ⊆ W := (closedBall_subset_closedBall hrR.le).trans hRW
  let P := fun x : E => z + radialRetraction r (x - z)
  have hPK (x : E) : P x ∈ K := by
    have hh := radialRetraction_mem_closedBall hr.le (x - z)
    rw [mem_closedBall, dist_zero_right] at hh
    change dist (z + radialRetraction r (x - z)) z ≤ r
    rw [dist_eq_norm, add_comm z, add_sub_cancel_right]
    exact hh
  have hPfix (x : E) (hx : x ∈ K) : P x = x := by
    change z + radialRetraction r (x - z) = x
    rw [radialRetraction_of_norm_le (show ‖x - z‖ ≤ r by rw [← dist_eq_norm]; exact mem_closedBall.mp hx)]
    abel
  have hPL : LipschitzWith 2 P := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (z + radialRetraction r (x - z)) (z + radialRetraction r (y - z)) ≤ (2 : ℝ) * dist x y
    rw [dist_add_left]
    simpa only [dist_sub_right, NNReal.coe_ofNat] using (lipschitzWith_radialRetraction hr.le).dist_le_mul (x - z) (y - z)
  let F := pChartFluxFactor ∘ A
  have hF : ContDiffOn ℝ 1 F W :=
    contDiffOn_pChartFluxFactor.comp hA (fun x hx => ⟨(hpos x hx).diag_pos, (hpos x hx).det_pos⟩)
  obtain ⟨m, M, hm, hM, hLM⟩ := exists_pChartFluxFactor_positive_bounds
    (isCompact_closedBall z r) ⟨z, mem_closedBall_self hr.le⟩
    (hA.continuousOn.mono hKW) (fun x hx => hpos x (hKW hx))
  obtain ⟨x₀, _, hMax⟩ := (isCompact_closedBall z r).exists_isMaxOn
    ⟨z, mem_closedBall_self hr.le⟩
    ((hF.continuousOn_fderiv_of_isOpen hW le_rfl).norm.mono hKW)
  let Λ := ‖fderiv ℝ F x₀‖
  have hΛ : 0 ≤ Λ := ContinuousLinearMap.opNorm_nonneg _
  have hLip (x y : E) (hx : x ∈ K) (hy : y ∈ K) : ‖F y - F x‖ ≤ Λ * ‖y - x‖ :=
    (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
      (fun a ha => ((hF.differentiableOn one_ne_zero) a (hKW ha)).differentiableAt (hW.mem_nhds (hKW ha)))
      (fun a ha => hMax ha) hx hy
  refine ⟨F ∘ P, m, M, 2 * Λ, hF.continuousOn.comp_continuous
    hPL.continuous (fun x => hKW (hPK x)), hm, hM, by positivity,
    fun x hx => congrArg F (hPfix x hx), fun x => hLM (P x) (hPK x), ?_⟩
  intro x y
  calc
    _ ≤ Λ * ‖P y - P x‖ := hLip _ _ (hPK x) (hPK y)
    _ ≤ Λ * (2 * ‖y - x‖) := mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm, NNReal.coe_ofNat] using hPL.dist_le_mul y x) hΛ
    _ = _ := by ring

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_chart_boundary_fluxFactor_extension
