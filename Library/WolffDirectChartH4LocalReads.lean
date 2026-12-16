import WolffDirectAdaptedChartH4
import WolffChartSobolevGraphNorm

noncomputable section

set_option maxHeartbeats 420000

open Filter Function Metric MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The direct interior estimates supply each quantitative H⁴ read
of a single physical L² inverse on the moving windows. -/
theorem exists_directChartGraph_H4_localReads_uniform
    {R lo hi M Czero Cdrift M₀ M₁ : ℝ} (hR : 2 < R)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hM : 0 ≤ M) (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V],
      ∀ (Ω U : ι → Opens E) (K : ι → Set E) {δ h : ℝ},
      (∀ i, IsCompact (K i)) →
      (∀ i, (Ω i : Set E) ⊆ K i) →
      (∀ i q, q ∈ K i → closedBall q δ ⊆ U i) →
      0 < h → 2*h ≤ δ →
      ∀ (J : ∀ i, V →L[ℝ] ChartValue (Ω i))
        (J₀ : ∀ i, V →L[ℝ] ChartValue (U i))
        (T₀ : V →L[ℝ] V)
        (A : ι → E → G →L[ℝ] E) (b : ι → E → E) (d : ι → E → ℝ),
      (∀ i v, ‖J₀ i v‖ ≤ ‖v‖) →
      (∀ i v, (J i v : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] (J₀ i v : E → ℝ)) →
      (∀ i q, q ∈ K i → ballOpens q (2*h) ≤ U i →
        LocalRescaledDriftBounds R lo hi M Czero Cdrift M₀ M₁
          (A i ∘ affineDilation q h) (fun y => h • b i (affineDilation q h y))
          (fun y => h ^ 2 * d i (affineDilation q h y))) →
      (∀ (F : ChartSobolevGraph U 2 J₀) i q, q ∈ K i → ballOpens q (2*h) ≤ U i →
        ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ballOpens q (2*h) →
        (∫ x in ballOpens q (2*h), J₀ i (T₀ F.val.1) x *
          (h ^ 2 * divergenceTestExpression (A i) (b i) (d i) φ x)) =
          ∫ x in ballOpens q (2*h), Wkp.value 2 (F.val.2 i) x * φ x) →
      ∀ (i : ι) (F : ChartSobolevGraph U 2 J₀),
        ∃ z : AffineSobolevSpace (Ω i) 4, Wkp.value 4 z = J i (T₀ F.val.1) ∧
          semiclassicalWkpNormSq h 4 z ≤
            C * (‖T₀ F.val.1‖ ^ 2 + semiclassicalWkpNormSq h 2 (F.val.2 i)) := by
  have hEst := @exists_chart_H4_of_direct_scaled_distribution_of_margin
    R lo hi M Czero Cdrift M₀ M₁ hR hlo hhi hM hZero hDrift
  refine Exists.elim hEst fun B hData => ?_
  have hB : 0 ≤ B := hData.1
  refine ⟨B,hB,?_⟩
  intro V _ _ Ω U K δ h hK hΩK hMargin hh hhδ J J₀ T₀ A b d hJ₀ hRead hLocal hTest i F
  let w : AffineSobolevSpace (U i) 0 := J₀ i (T₀ F.val.1)
  have hw : Wkp.value 0 w = J₀ i (T₀ F.val.1) := by simp only [Wkp.value_zero,w]
  have hW : semiclassicalWkpNormSq h 0 w ≤ ‖T₀ F.val.1‖ ^ 2 := by
    rw [semiclassicalWkpNormSq, hw]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hJ₀ i _)
  obtain ⟨z,hz,hzN⟩ := hData.2 (Ω := Ω i) (V := U i) (K₀ := K i) (δ := δ)
    (hK i) (hΩK i) (hMargin i) hh hhδ w (F.val.2 i)
    (A i) (b i) (d i) (hLocal i) (by
      intro q hq hb φ hφ hs
      rw [hw]
      exact hTest F i q hq hb φ hφ hs)
  rw [hw] at hz
  exact ⟨z,Lp.ext (hz.trans (hRead i _).symm),
    hzN.trans (mul_le_mul_of_nonneg_left (add_le_add hW le_rfl) hB)⟩
/-- The direct interior estimates supply each quantitative H⁴ read
of a single physical L² inverse on the moving windows. -/
theorem exists_directChartGraph_H4_localReads
    {R lo hi M Czero Cdrift M₀ M₁ : ℝ} (hR : 2 < R)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hM : 0 ≤ M) (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Ω U : ι → Opens E) (K : ι → Set E) {δ h : ℝ},
      (∀ i, IsCompact (K i)) →
      (∀ i, (Ω i : Set E) ⊆ K i) →
      (∀ i q, q ∈ K i → closedBall q δ ⊆ U i) →
      0 < h → 2*h ≤ δ →
      ∀ (J : ∀ i, V →L[ℝ] ChartValue (Ω i))
        (J₀ : ∀ i, V →L[ℝ] ChartValue (U i))
        (T₀ : V →L[ℝ] V)
        (A : ι → E → G →L[ℝ] E) (b : ι → E → E) (d : ι → E → ℝ),
      (∀ i v, ‖J₀ i v‖ ≤ ‖v‖) →
      (∀ i v, (J i v : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] (J₀ i v : E → ℝ)) →
      (∀ i q, q ∈ K i → ballOpens q (2*h) ≤ U i →
        LocalRescaledDriftBounds R lo hi M Czero Cdrift M₀ M₁
          (A i ∘ affineDilation q h) (fun y => h • b i (affineDilation q h y))
          (fun y => h ^ 2 * d i (affineDilation q h y))) →
      (∀ (F : ChartSobolevGraph U 2 J₀) i q, q ∈ K i → ballOpens q (2*h) ≤ U i →
        ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ballOpens q (2*h) →
        (∫ x in ballOpens q (2*h), J₀ i (T₀ F.val.1) x *
          (h ^ 2 * divergenceTestExpression (A i) (b i) (d i) φ x)) =
          ∫ x in ballOpens q (2*h), Wkp.value 2 (F.val.2 i) x * φ x) →
      ∀ (i : ι) (F : ChartSobolevGraph U 2 J₀),
        ∃ z : AffineSobolevSpace (Ω i) 4, Wkp.value 4 z = J i (T₀ F.val.1) ∧
          semiclassicalWkpNormSq h 4 z ≤
            C * (‖T₀ F.val.1‖ ^ 2 + semiclassicalWkpNormSq h 2 (F.val.2 i)) := by
  obtain ⟨C,hC,hLoc⟩ := @exists_directChartGraph_H4_localReads_uniform ι
    R lo hi M Czero Cdrift M₀ M₁ hR hlo hhi hM hZero hDrift
  exact ⟨C,hC,hLoc V⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_directChartGraph_H4_localReads_uniform

#print axioms PLaplaceGenus.Wolff.exists_directChartGraph_H4_localReads
