module

public import WolffChartLinearOps

public section

noncomputable section
open MeasureTheory Filter Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Opens E}

local notation "ν" => Measure.restrict (volume : Measure E) Ω

/-- A finite family of pointwise multipliers on a fixed canonical weak graph,
with a common operator norm bound. -/
structure ChartMultipliers (Ω : Opens E) (k : ℕ) (ι : Type*) (C : ℝ) where
  coefficient : ι → E → ℝ
  operator : ι → ChartH Ω k →L[ℝ] ChartH Ω k
  value : ∀ i u, (Wkp.value k (operator i u) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
    fun x => coefficient i x * Wkp.value k u x
  norm_le : ∀ i, ‖operator i‖ ≤ C

theorem exists_chart_H3_multipliers {ι : Type*} (H : HasH3Mul Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ι → ChartH Ω 3) (f : ι → E → ℝ) (B : ℝ),
      0 ≤ B → (∀ i, ‖u i‖ ≤ B) →
      (∀ i, (Wkp.value 3 (u i) : E → ℝ) =ᵐ[ν] f i) →
      ∃ M : ChartMultipliers Ω 3 ι (C * B), M.coefficient = f := by
  obtain ⟨C, mul, hC, hbound, hval⟩ := H
  refine ⟨C, hC, ?_⟩
  intro u f B hB hu hfu
  refine ⟨⟨f, (fun i => mul (u i)), ?_, ?_⟩, rfl⟩
  · intro i v
    filter_upwards [hval (u i) v, hfu i] with x hx hu
    rw [hx, hu]
  · intro i
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hB)
    intro v
    exact (hbound (u i) v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hu i) hC) (norm_nonneg _))

theorem exists_chart_smooth_multipliers {ι : Type*} (k : ℕ)
    (hΩ : IsCompact (closure (Ω : Set E))) (f : ι → E → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i (u : ChartH Ω k), ∃ v : ChartH Ω k,
      (Wkp.value k v : E → ℝ) =ᵐ[ν] (fun x => f i x * Wkp.value k u x) ∧
        ‖v‖ ≤ C * ‖u‖) :
    ∃ M : ChartMultipliers Ω k ι C, M.coefficient = f := by
  have hm (i : ι) := exists_chart_smooth_multiplierL k (hf i) hΩ hC (h i)
  choose M hval hn using hm
  exact ⟨⟨f, M, hval, hn⟩, rfl⟩

end PLaplaceGenus.Wolff
