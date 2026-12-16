import FactoredGradientRecoveryRegularity
import WeightedChartFluxFactor
import WeakWeightedPChartSubquadraticC1


open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped ENNReal Topology ContDiff Distributions Gradient InnerProductSpace Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 700000 in
theorem contDiffOn_succ_offCritical_of_dual_pChartFlux
    {n : ℕ∞ω} (hn : n ≠ ω) {U V : Opens E} (hVU : V ≤ U) {q : ℝ} {B : E → Mat₂}
    (hB : ContDiffOn ℝ n B U) (hBpos : ∀ x ∈ U, (B x).PosDef)
    {v w₀ : E → ℝ} (hv : ContDiffOn ℝ 1 v V)
    (hwCn : ContDiffOn ℝ (n + 1) w₀ ((V : Set E) ∩ {x | ∇ w₀ x ≠ 0}))
    (hPoint : EqOn (fun x => weakChartQuarterTurn (∇ v x))
      (fun x => WithLp.toLp 2 (pChartFlux q (B x) (WithLp.ofLp (∇ w₀ x)))) V) :
    ContDiffOn ℝ (n + 1) v ((V : Set E) ∩ {x | ∇ v x ≠ 0}) := by
  let L := pChartFluxFactor ∘ B
  let C : E →L[ℝ] E := -weakChartQuarterTurn
  have hL : ContDiffOn ℝ n L U :=
    contDiffOn_pChartFluxFactor.comp hB (fun x hx => ⟨(hBpos x hx).diag_pos, (hBpos x hx).det_pos⟩)
  refine contDiffOn_succ_offCritical_of_factored_gradient_recovery hn
    (C := C) (p := q) (hL.mono hVU) hv hwCn (fun x hx => ?_)
  have hFact :
      factoredGradientFlux (q - 2) (pChartFluxFactor (B x)) (∇ w₀ x) =
        WithLp.toLp 2 (pChartFlux q (B x) (WithLp.ofLp (∇ w₀ x))) :=
    factoredGradientFlux_pChartFluxFactor q (hBpos x (hVU hx)) (∇ w₀ x)
  have hEq : weakChartQuarterTurn (∇ v x) =
      factoredGradientFlux (q - 2) (pChartFluxFactor (B x)) (∇ w₀ x) :=
    (hPoint hx).trans hFact.symm
  calc
    ∇ v x = C (weakChartQuarterTurn (∇ v x)) := by
      change _ = -weakChartQuarterTurn (weakChartQuarterTurn (∇ v x))
      rw [weakChartQuarterTurn_square, neg_neg]
    _ = _ := congrArg (fun y : E => C y) hEq

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_succ_offCritical_of_dual_pChartFlux
