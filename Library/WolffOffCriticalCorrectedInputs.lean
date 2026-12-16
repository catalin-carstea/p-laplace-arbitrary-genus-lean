import WolffDevelopingCorrectedC1
import WeightedChartPFluxRegularity

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti Matrix
open scoped ContDiff Topology Gradient ENNReal Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal nonlinear corrected chart scalar has the C¹
input needed by the off-critical bootstrap. -/
theorem correctedChartFunction_contDiffOn_one
    {Ω : Opens E} {h : ℝ} (hh : 0 < h) {r : ChartH Ω 4}
    (J : PhysicalClosedH4Jet Ω h r) {u₀ : E → ℝ} (hu₀ : ContDiffOn ℝ 1 u₀ Ω) :
    ContDiffOn ℝ 1 (correctedChartFunction J u₀) Ω := by
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : ContDiff ℝ 1 (fun x : E => x 0 / h) := π.contDiff.div_const h
  exact hu₀.add ((Real.contDiff_exp.comp hp).contDiffOn.mul (J.contDiffOn_one_value hh))

/-- The manuscript's positive weight and smooth metric give the actual
smooth positive-definite matrix in the tested chart equation. -/
theorem correctedWeightedPChartMatrix_smooth_posDef
    {p : ℝ} {Ω : Opens E} {γ : E → ℝ} {G : E → Mat₂}
    (hγ : ContDiffOn ℝ ∞ γ Ω) (hγ₀ : ∀ x ∈ Ω, 0 < γ x)
    (hG : ContDiffOn ℝ ∞ G Ω) (hG₀ : ∀ x ∈ Ω, (G x).PosDef) :
    ContDiffOn ℝ ∞ (fun x => weightedPChartMatrix p (γ x) (G x)) Ω ∧
      ∀ x ∈ Ω, (weightedPChartMatrix p (γ x) (G x)).PosDef :=
  ⟨contDiffOn_weightedPChartMatrix hγ hγ₀ hG hG₀,
    fun x hx => weightedPChartMatrix_posDef p (hγ₀ x hx) (hG₀ x hx)⟩

#print axioms correctedChartFunction_contDiffOn_one
#print axioms correctedWeightedPChartMatrix_smooth_posDef
end PLaplaceGenus.Wolff
