module

public import WolffChartMultipliers

public section

noncomputable section
open MeasureTheory Filter Set TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Opens E}
local notation "ν" => Measure.restrict (volume : Measure E) Ω

abbrev ChartVector (Ω : Opens E) (k : ℕ) := Fin 2 → ChartH Ω k

@[expose] def chartAxis (i : Fin 2) : E := EuclideanSpace.basisFun (Fin 2) ℝ i

@[simp] theorem norm_chartAxis (i : Fin 2) : ‖chartAxis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i

@[expose] def chartFrameDirectional {k : ℕ} {C : ℝ}
    (M : ChartMultipliers Ω k (Fin 2 × Fin 2) C) (i : Fin 2) :
    ChartH Ω (k + 1) →L[ℝ] ChartH Ω k :=
  ∑ j, (M.operator (i,j)).comp (sobolevDirectionalL k (chartAxis j))

theorem chartFrameDirectional_value_ae {k : ℕ} {C : ℝ}
    (M : ChartMultipliers Ω k (Fin 2 × Fin 2) C) (i : Fin 2) (u : ChartH Ω (k + 1)) :
    (Wkp.value k (chartFrameDirectional M i u) : E → ℝ) =ᵐ[ν] fun x =>
      ∑ j, M.coefficient (i,j) x * chartDirectionalRead k (chartAxis j) u x := by
  have hterms (j : Fin 2) :
      (Wkp.value k (M.operator (i,j) (sobolevDirectionalL k (chartAxis j) u)) : E → ℝ) =ᵐ[ν]
        fun x => M.coefficient (i,j) x * chartDirectionalRead k (chartAxis j) u x := by
    filter_upwards [M.value (i,j) (sobolevDirectionalL k (chartAxis j) u),
      chartDirectionalL_value_ae k (chartAxis j) u] with x h₁ h₂
    rw [h₁, h₂]
  simp only [chartFrameDirectional, sum_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [chart_value_finset_sum_ae k Finset.univ
    (fun j => M.operator (i,j) (sobolevDirectionalL k (chartAxis j) u)),
    ae_all_iff.mpr hterms] with x hx hj
  rw [hx]
  exact Finset.sum_congr rfl (fun j _ => hj j)

theorem norm_chartFrameDirectional_le {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (M : ChartMultipliers Ω k (Fin 2 × Fin 2) C) (i : Fin 2) (u : ChartH Ω (k + 1)) :
    ‖chartFrameDirectional M i u‖ ≤ 2 * C * ‖u‖ := by
  simp only [chartFrameDirectional, sum_apply, ContinuousLinearMap.comp_apply]
  calc
    _ ≤ ∑ j : Fin 2, ‖M.operator (i,j) (sobolevDirectionalL k (chartAxis j) u)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, C * ‖u‖ := Finset.sum_le_sum fun j _ => by
      have hb := (sobolevDirectionalL_norm_le k (chartAxis j) u)
      rw [norm_chartAxis, one_mul] at hb
      exact ((M.operator (i,j)).le_opNorm _).trans <|
        mul_le_mul (M.norm_le _) hb (norm_nonneg _) hC
    _ = _ := by simp; ring

@[expose] def chartFrameDivergence {k : ℕ} {C : ℝ}
    (M : ChartMultipliers Ω k (Fin 2 × Fin 2) C) :
    ChartVector Ω (k + 1) →L[ℝ] ChartH Ω k :=
  ∑ i, (chartFrameDirectional M i).comp (ContinuousLinearMap.proj i)

theorem chartFrameDivergence_value_ae {k : ℕ} {C : ℝ}
    (M : ChartMultipliers Ω k (Fin 2 × Fin 2) C) (u : ChartVector Ω (k + 1)) :
    (Wkp.value k (chartFrameDivergence M u) : E → ℝ) =ᵐ[ν] fun x => ∑ i, ∑ j,
      M.coefficient (i,j) x * chartDirectionalRead k (chartAxis j) (u i) x := by
  have ht (i : Fin 2) := chartFrameDirectional_value_ae M i (u i)
  simp only [chartFrameDivergence, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  filter_upwards [chart_value_finset_sum_ae k Finset.univ (fun i => chartFrameDirectional M i (u i)),
    ae_all_iff.mpr ht] with x hx hi
  rw [hx]
  exact Finset.sum_congr rfl (fun i _ => hi i)

theorem norm_chartFrameDivergence_le {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (M : ChartMultipliers Ω k (Fin 2 × Fin 2) C) (u : ChartVector Ω (k + 1)) :
    ‖chartFrameDivergence M u‖ ≤ 4 * C * ‖u‖ := by
  simp only [chartFrameDivergence, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  calc
    _ ≤ ∑ i, ‖chartFrameDirectional M i (u i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 2, 2 * C * ‖u‖ := Finset.sum_le_sum fun i _ =>
      (norm_chartFrameDirectional_le hC M i (u i)).trans <|
        mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (by positivity)
    _ = _ := by simp; ring

@[expose] def chartMatrixMul {k : ℕ} {C : ℝ}
    (M : ChartMultipliers Ω k (Fin 2 × Fin 2) C) :
    ChartVector Ω k →L[ℝ] ChartVector Ω k :=
  ContinuousLinearMap.pi fun i => ∑ j, (M.operator (i,j)).comp (ContinuousLinearMap.proj j)

theorem chartMatrixMul_value_ae {k : ℕ} {C : ℝ}
    (M : ChartMultipliers Ω k (Fin 2 × Fin 2) C) (u : ChartVector Ω k) (i : Fin 2) :
    (Wkp.value k (chartMatrixMul M u i) : E → ℝ) =ᵐ[ν] fun x =>
      ∑ j, M.coefficient (i,j) x * Wkp.value k (u j) x := by
  have ht (j : Fin 2) := M.value (i,j) (u j)
  simp only [chartMatrixMul, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  filter_upwards [chart_value_finset_sum_ae k Finset.univ (fun j => M.operator (i,j) (u j)),
    ae_all_iff.mpr ht] with x hx hj
  rw [hx]
  exact Finset.sum_congr rfl (fun j _ => hj j)

theorem norm_chartMatrixMul_le {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (M : ChartMultipliers Ω k (Fin 2 × Fin 2) C) (u : ChartVector Ω k) :
    ‖chartMatrixMul M u‖ ≤ 2 * C * ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  simp only [chartMatrixMul, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  calc
    _ ≤ ∑ j, ‖M.operator (i,j) (u j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, C * ‖u‖ := Finset.sum_le_sum fun j _ =>
      ((M.operator (i,j)).le_opNorm _).trans <|
        mul_le_mul (M.norm_le _) (norm_le_pi_norm u j) (norm_nonneg _) hC
    _ = _ := by simp; ring

#print axioms chartFrameDivergence_value_ae
#print axioms norm_chartFrameDivergence_le
#print axioms chartMatrixMul_value_ae
#print axioms norm_chartMatrixMul_le
end PLaplaceGenus.Wolff
