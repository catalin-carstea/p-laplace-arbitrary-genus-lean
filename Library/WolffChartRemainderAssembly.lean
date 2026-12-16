module

public import WolffChartFrameOps

public section

noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory Filter Set TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Opens E}
local notation "ν" => Measure.restrict (volume : Measure E) Ω

/-- The rescaled field jet `e₁ u + 𝒟′u`. The physical h is accounted
for by the affine identity for a weak gradient. -/
@[expose] def chartInputJet {C : ℝ} (B : ChartMultipliers Ω 3 (Fin 2 × Fin 2) C) :
    ChartH Ω 4 →L[ℝ] ChartVector Ω 3 :=
  ContinuousLinearMap.pi fun i =>
    ((if i = 0 then (1 : ℝ) else 0) • Wkp.lowerOrderL 3) + chartFrameDirectional B i

theorem norm_chartInputJet_le {C : ℝ} (hC : 0 ≤ C)
    (B : ChartMultipliers Ω 3 (Fin 2 × Fin 2) C) (u : ChartH Ω 4) :
    ‖chartInputJet B u‖ ≤ (1 + 2 * C) * ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  let t : ℝ := if i = 0 then 1 else 0
  have ht : ‖t‖ ≤ 1 := by dsimp [t]; split <;> norm_num
  have hz : ‖t • Wkp.lowerOrder 3 u‖ ≤ ‖u‖ := by
    rw [norm_smul]
    exact (mul_le_mul ht (Wkp.norm_lowerOrder_le 3 u) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  simp only [chartInputJet, ContinuousLinearMap.pi_apply, add_apply, smul_apply]
  rw [Wkp.lowerOrderL_apply 3 u]
  change ‖t • Wkp.lowerOrder 3 u + chartFrameDirectional B i u‖ ≤ _
  have h := add_le_add hz (norm_chartFrameDirectional_le hC B i u)
  exact (norm_add_le _ _).trans (h.trans_eq (by ring))

theorem chartInputJet_value_ae {C : ℝ}
    (B : ChartMultipliers Ω 3 (Fin 2 × Fin 2) C) (u : ChartH Ω 4) (i : Fin 2) :
    (Wkp.value 3 (chartInputJet B u i) : E → ℝ) =ᵐ[ν] fun x =>
      (if i = 0 then Wkp.value 4 u x else 0) + ∑ j,
        B.coefficient (i,j) x * chartDirectionalRead 3 (chartAxis j) u x := by
  simp only [chartInputJet, ContinuousLinearMap.pi_apply, add_apply, smul_apply]
  rw [Wkp.lowerOrderL_apply 3 u]
  filter_upwards [chart_value_linear_combination_ae (if i = 0 then (1 : ℝ) else 0)
    (Wkp.lowerOrder 3 u) (chartFrameDirectional B i u), chartFrameDirectional_value_ae B i u]
    with x hx hF
  rw [hx, hF, ← Wkp.value_succ 3 u]
  by_cases hi : i = 0 <;> simp [hi]

/-- The relative displacement `Pᵀ(e₁ u + 𝒟′u)` on a rescaled chart. -/
@[expose] def chartRelativeDisplacement {C P : ℝ}
    (B : ChartMultipliers Ω 3 (Fin 2 × Fin 2) C)
    (transposed : ChartMultipliers Ω 3 (Fin 2 × Fin 2) P) :
    ChartH Ω 4 →L[ℝ] ChartVector Ω 3 :=
  (chartMatrixMul transposed).comp (chartInputJet B)

theorem norm_chartRelativeDisplacement_le {C P : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P)
    (B : ChartMultipliers Ω 3 (Fin 2 × Fin 2) C)
    (transposed : ChartMultipliers Ω 3 (Fin 2 × Fin 2) P) (u : ChartH Ω 4) :
    ‖chartRelativeDisplacement B transposed u‖ ≤ (2 * P * (1 + 2 * C)) * ‖u‖ := by
  refine (norm_chartMatrixMul_le hP transposed (chartInputJet B u)).trans ?_
  calc
    _ ≤ 2 * P * ((1 + 2 * C) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (norm_chartInputJet_le hC B u) (by positivity)
    _ = _ := by ring

theorem chartRelativeDisplacement_value_ae {C P : ℝ}
    (B : ChartMultipliers Ω 3 (Fin 2 × Fin 2) C)
    (transposed : ChartMultipliers Ω 3 (Fin 2 × Fin 2) P) (u : ChartH Ω 4) (i : Fin 2) :
    (Wkp.value 3 (chartRelativeDisplacement B transposed u i) : E → ℝ) =ᵐ[ν] fun x =>
      ∑ j, transposed.coefficient (i,j) x *
        ((if j = 0 then Wkp.value 4 u x else 0) +
          ∑ m, B.coefficient (j,m) x * chartDirectionalRead 3 (chartAxis m) u x) := by
  have ht (j : Fin 2) := chartInputJet_value_ae B u j
  filter_upwards [chartMatrixMul_value_ae transposed (chartInputJet B u) i, ae_all_iff.mpr ht]
    with x hx hj
  change Wkp.value 3 (chartMatrixMul transposed (chartInputJet B u) i) x = _
  rw [hx]
  exact Finset.sum_congr rfl (fun j _ => congrArg (transposed.coefficient (i,j) x * ·) (hj j))

/-- Zeroth-order readout plus rescaled frame divergence, followed by division
by the smooth factor `κₚγ`. -/
@[expose] def chartAfterFlux {C K : ℝ} (p : ℝ)
    (B : ChartMultipliers Ω 2 (Fin 2 × Fin 2) C)
    (divide : ChartMultipliers Ω 2 Unit K) :
    ChartVector Ω 3 →L[ℝ] ChartH Ω 2 :=
  (divide.operator ()).comp
    ((p - 1) • ((Wkp.lowerOrderL 2).comp (ContinuousLinearMap.proj (0 : Fin 2))) +
      chartFrameDivergence B)

theorem norm_chartAfterFlux_le {C K : ℝ} (p : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (B : ChartMultipliers Ω 2 (Fin 2 × Fin 2) C)
    (divide : ChartMultipliers Ω 2 Unit K) (u : ChartVector Ω 3) :
    ‖chartAfterFlux p B divide u‖ ≤ (K * (|p - 1| + 4 * C)) * ‖u‖ := by
  have h₀ : ‖(p - 1) • Wkp.lowerOrder 2 (u 0)‖ ≤ |p - 1| * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((Wkp.norm_lowerOrder_le 2 (u 0)).trans (norm_le_pi_norm u 0)) (abs_nonneg _)
  have hd := norm_chartFrameDivergence_le hC B u
  have hM := (divide.operator ()).le_opNorm
    ((p - 1) • Wkp.lowerOrder 2 (u 0) + chartFrameDivergence B u)
  simp only [chartAfterFlux, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply]
  rw [Wkp.lowerOrderL_apply 2 (u 0)]
  refine hM.trans ?_
  exact (mul_le_mul (divide.norm_le ()) ((norm_add_le _ _).trans (add_le_add h₀ hd))
    (norm_nonneg _) hK).trans_eq (by ring)

theorem chartAfterFlux_value_ae {C K : ℝ} (p : ℝ)
    (B : ChartMultipliers Ω 2 (Fin 2 × Fin 2) C)
    (divide : ChartMultipliers Ω 2 Unit K) (u : ChartVector Ω 3) :
    (Wkp.value 2 (chartAfterFlux p B divide u) : E → ℝ) =ᵐ[ν] fun x =>
      divide.coefficient () x * ((p - 1) * Wkp.value 3 (u 0) x +
        ∑ i, ∑ j, B.coefficient (i,j) x * chartDirectionalRead 2 (chartAxis j) (u i) x) := by
  simp only [chartAfterFlux, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply]
  rw [Wkp.lowerOrderL_apply 2 (u 0)]
  filter_upwards [divide.value () ((p - 1) • Wkp.lowerOrder 2 (u 0) + chartFrameDivergence B u),
    chart_value_linear_combination_ae (p - 1) (Wkp.lowerOrder 2 (u 0)) (chartFrameDivergence B u),
    chartFrameDivergence_value_ae B u] with x h₀ h₁ hd
  rw [h₀, h₁, hd, ← Wkp.value_succ 2 (u 0)]

#print axioms chartRelativeDisplacement_value_ae
#print axioms norm_chartRelativeDisplacement_le
#print axioms chartAfterFlux_value_ae
#print axioms norm_chartAfterFlux_le
end PLaplaceGenus.Wolff
