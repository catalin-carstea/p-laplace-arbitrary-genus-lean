import WolffNormalizedChartGraphRealization
import Proof.WolffWeightedCorrectionFixedPoint

noncomputable section

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency true

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {ι κ M Y : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace M] [MeasurableSpace Y]
  {μ : Measure M} {ν : Measure Y}
  {Ω : ι → Opens E} {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
  {U : κ → Opens E} {L : ∀ i, Lp ℝ 2 ν →L[ℝ] ChartValue (U i)}

/-- Solve the fixed point with correction and forcing norms on separate graph
domains. The correction is retained in the larger graph throughout the iteration. -/
theorem exists_surfaceGraph_correction_distinct_domains {k l : ℕ}
    (R : ChartSobolevGraph U l L →ₗ[ℝ] ChartSobolevGraph Ω k J)
    (N : ChartSobolevGraph Ω k J → ChartSobolevGraph U l L)
    (err : ChartSobolevGraph U l L)
    {h δ C_R C_E C_N : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hhδ : h^2 ≤ δ)
    (hR₀ : 0 ≤ C_R) (hN₀ : 0 ≤ C_N)
    (hR : ∀ f, normalizedSurfaceGraphNorm h (R f) ≤ (C_R / h) * normalizedSurfaceGraphNorm h f)
    (hErr : normalizedSurfaceGraphNorm h err ≤ C_E * h^4) (hNzero : N 0 = 0)
    (hN : ∀ r v : ChartSobolevGraph Ω k J,
      normalizedSurfaceGraphNorm h r ≤ δ → normalizedSurfaceGraphNorm h v ≤ δ →
      normalizedSurfaceGraphNorm h (N r - N v) ≤
        C_N * (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h v) *
          normalizedSurfaceGraphNorm h (r - v))
    (hself : C_R * (C_E + C_N) * h ≤ 1) (hcontr : 2 * C_R * C_N * h < 1) :
    ∃ r : ChartSobolevGraph Ω k J, normalizedSurfaceGraphNorm h r ≤ h^2 ∧
      normalizedSurfaceGraphNorm h r ≤ C_R * (C_E + C_N) * h^3 ∧
      -R (err + N r) = r := by
  refine @exists_correction_fixedPoint_of_norm_read
    (ChartSobolevGraph Ω k J) (ChartSobolevGraph U l L)
    (ChartGraphJetProduct Ω k (Lp ℝ 2 μ)) (ChartGraphJetProduct U l (Lp ℝ 2 ν))
    (by infer_instance) (by infer_instance) (chartSobolevGraph_completeSpace Ω k J)
    (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
    (by infer_instance) (by infer_instance)
    (normalizedChartGraphJet (Ω := Ω) (J := J) h k)
    (normalizedChartGraphJet (Ω := U) (J := L) h l)
    ⟨h / h^k, by positivity⟩
    (antilipschitz_normalizedChartGraphJet (Ω := Ω) (J := J) hh h₁ k)
    (antilipschitz_normalizedChartGraphJet (Ω := U) (J := L) hh h₁ l).injective
    (normalizedSurfaceGraphNorm h (Ω := Ω) (J := J) (k := k))
    (normalizedSurfaceGraphNorm h (Ω := U) (J := L) (k := l))
    (norm_normalizedChartGraphJet (Ω := Ω) (J := J) hh k)
    (norm_normalizedChartGraphJet (Ω := U) (J := L) hh l)
    R N err h δ C_R C_E C_N
    hh hhδ hR₀ hN₀ ?_ hErr hNzero ?_ hself hcontr
  · intro f
    exact hR f
  · intro r v hr hv
    exact hN r v hr hv

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_surfaceGraph_correction_distinct_domains
