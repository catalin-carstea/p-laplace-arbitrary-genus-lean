import HolderMetricReadouts
import ChartMetricReadoutDerivative

noncomputable section

set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter Matrix TauCeti
open scoped NNReal Topology Matrix

namespace PLaplaceGenus

variable {X E W : Type*} [MetricSpace X] [Nonempty X] {α : ℝ≥0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "H" => HolderSpace α X ℝ
local notation "L" => E →L[ℝ] ℝ
local notation "M" R => Matrix (Fin 2) (Fin 2) R

/-- Analytic Hölder readings of the metric, weight, and their first jets give
analytic readings of the inverse-metric and the weighted density, including
their first jets. The first-jet formulas agree with the chart derivatives on
any direction in which the supplied first readings represent derivatives. -/
theorem exists_holder_metricFirstJets_analytic
    (G : W → M H) (DG : W → Fin 2 → M H)
    (wσ : W → H) (dwσ : W → Fin 2 → H) (w₀ : W)
    (haG : ∀ i j, AnalyticAt ℝ (fun w => G w i j) w₀)
    (haDG : ∀ k i j, AnalyticAt ℝ (fun w => DG w k i j) w₀)
    (hσ : AnalyticAt ℝ wσ w₀) (hdσ : ∀ k, AnalyticAt ℝ (fun w => dwσ w k) w₀)
    {m : ℝ} (hm : 0 < m)
    (hdet : ∀ x, m ≤ (Matrix.of (fun i j => G w₀ i j x)).det) :
    ∃ (C B : W → M H) (DC DB : W → Fin 2 → M H),
      (∀ i j, AnalyticAt ℝ (fun w => C w i j) w₀) ∧
      (∀ i j, AnalyticAt ℝ (fun w => B w i j) w₀) ∧
      (∀ k i j, AnalyticAt ℝ (fun w => DC w k i j) w₀) ∧
      (∀ k i j, AnalyticAt ℝ (fun w => DB w k i j) w₀) ∧
      ∀ᶠ w in 𝓝 w₀, ∀ x,
        let g := Matrix.of (fun i j => G w i j x)
        0 < g.det ∧
        (∀ i j, C w i j x = g⁻¹ i j ∧ B w i j x = wσ w x * Real.sqrt g.det * g⁻¹ i j) ∧
        ∀ (k : Fin 2) (d : M L) (dσ : L) (v : E),
          (∀ i j, DG w k i j x = d i j v) → dwσ w k x = dσ v → ∀ i j,
          DC w k i j x = chartMetricInverseDerivative g d i j v ∧
            DB w k i j x = chartMetricWeightedInverseDerivative g d (wσ w x) dσ i j v := by
  obtain ⟨C, S, N, I, hC, hS, hN, hI, hRead⟩ :=
    exists_holder_metric_readouts_analytic G w₀ haG hm hdet
  let adj (A : M H) : M H := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
  have hAdj (A : W → M H) (hA : ∀ i j, AnalyticAt ℝ (fun w => A w i j) w₀) (i j : Fin 2) :
      AnalyticAt ℝ (fun w => adj (A w) i j) w₀ := by
    fin_cases i <;> fin_cases j
    · exact hA 1 1
    · exact (hA 0 1).neg
    · exact (hA 1 0).neg
    · exact hA 0 0
  let dDet (w : W) (k : Fin 2) : H :=
    (G w 0 0 * DG w k 1 1 + G w 1 1 * DG w k 0 0) -
      (G w 0 1 * DG w k 1 0 + G w 1 0 * DG w k 0 1)
  have hDet (k : Fin 2) : AnalyticAt ℝ (fun w => dDet w k) w₀ := by
    unfold dDet
    exact (((haG 0 0).mul (haDG k 1 1)).add ((haG 1 1).mul (haDG k 0 0))).sub
      (((haG 0 1).mul (haDG k 1 0)).add ((haG 1 0).mul (haDG k 0 1)))
  let dS (w : W) (k : Fin 2) : H := (1 / 2 : ℝ) • (N w * dDet w k)
  let dI (w : W) (k : Fin 2) : H := -(I w * I w) * dDet w k
  let DC (w : W) (k : Fin 2) : M H :=
    Matrix.of fun i j => I w * adj (DG w k) i j + adj (G w) i j * dI w k
  let B (w : W) : M H := Matrix.of fun i j => (wσ w * S w) * C w i j
  let DB (w : W) (k : Fin 2) : M H :=
    Matrix.of fun i j => (wσ w * S w) * DC w k i j + C w i j * (wσ w * dS w k + S w * dwσ w k)
  have hDa (k i j : Fin 2) : AnalyticAt ℝ (fun w => DC w k i j) w₀ := by
    exact (hI.mul (hAdj (fun w => DG w k) (haDG k) i j)).add
      ((hAdj G haG i j).mul (((hI.mul hI).neg).mul (hDet k)))
  have hBa (i j : Fin 2) : AnalyticAt ℝ (fun w => B w i j) w₀ :=
    (hσ.mul hS).mul (hC i j)
  have hDBa (k i j : Fin 2) : AnalyticAt ℝ (fun w => DB w k i j) w₀ := by
    have hS' : AnalyticAt ℝ (fun w => dS w k) w₀ :=
      (hN.mul (hDet k)).const_smul (c := (1 / 2 : ℝ))
    exact ((hσ.mul hS).mul (hDa k i j)).add
      ((hC i j).mul ((hσ.mul hS').add (hS.mul (hdσ k))))
  refine ⟨C, B, DC, DB, hC, hBa, hDa, hDBa, ?_⟩
  filter_upwards [hRead] with w hw x
  obtain ⟨hCx, hSx, hNx, hIx, hpos⟩ := hw x
  let g := Matrix.of (fun i j => G w i j x)
  refine ⟨hpos, fun i j => ⟨hCx i j, ?_⟩, ?_⟩
  · simp only [B, Matrix.of_apply, HolderSpace.mul_apply, hSx, hCx]
  · intro k d dσ v hd hdσx i j
    have hed : dDet w k x = chartMetricDetDerivative g d v := by
      simp only [dDet, chartMetricDetDerivative, g, Matrix.of_apply, HolderSpace.mul_apply,
        HolderSpace.add_apply, HolderSpace.sub_apply, _root_.add_apply,
        _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hd]
    have hAd (i j : Fin 2) :
        adj (DG w k) i j x = chartMetricAdjugateDerivative d i j v := by
      fin_cases i <;> fin_cases j <;>
        simp [adj, chartMetricAdjugateDerivative, HolderSpace.neg_apply, hd]
    have hAv (i j : Fin 2) : adj (G w) i j x = g.adjugate i j := by
      rw [Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [adj, g, HolderSpace.neg_apply]
    have hDC : DC w k i j x = chartMetricInverseDerivative g d i j v := by
      change (I w * adj (DG w k) i j + adj (G w) i j * dI w k) x = _
      simp only [dI, HolderSpace.add_apply, HolderSpace.mul_apply, HolderSpace.neg_apply,
        hIx, hed, hAd, hAv, chartMetricInverseDerivative, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul, pow_two, _root_.mul_inv_rev, g]
    have hdS : dS w k x = chartMetricVolumeDerivative g d v := by
      simp only [dS, HolderSpace.smul_apply, HolderSpace.mul_apply, hNx, hed,
        chartMetricVolumeDerivative, _root_.smul_apply, smul_eq_mul]
      rw [one_div, one_div, _root_.mul_inv_rev]
      ring
    refine ⟨hDC, ?_⟩
    change ((wσ w * S w) * DC w k i j + C w i j * (wσ w * dS w k + S w * dwσ w k)) x = _
    simp only [HolderSpace.mul_apply, HolderSpace.add_apply, hCx, hSx, hdσx, hdS, hDC,
      chartMetricWeightedInverseDerivative, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, g]

#print axioms exists_holder_metricFirstJets_analytic

end PLaplaceGenus
