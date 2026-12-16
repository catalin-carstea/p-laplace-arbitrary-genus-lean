import WolffDirectChartH4LocalReads
import WolffChartGraphRightInverse

noncomputable section

set_option maxHeartbeats 1600000

open Filter Function Metric MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)

universe u v

variable {ι : Type u} [Fintype ι]

/-- The local H⁴ constant depends only on the uniform rescaled bounds. -/
def wolffDirectLocalH4Constant (_M : Type v) {C : ℝ} (hC : 0 ≤ C) : ℝ :=
  (@exists_directChartGraph_H4_localReads_uniform.{u,v} ι 3 (1/2) (3/2) C C C C C
    (by norm_num) (by norm_num) (by norm_num) hC hC hC).choose

omit [Fintype ι] in
theorem wolffDirectLocalH4Constant_nonneg (M : Type v) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ wolffDirectLocalH4Constant (ι := ι) M hC :=
  (@exists_directChartGraph_H4_localReads_uniform.{u,v} ι 3 (1/2) (3/2) C C C C C
    (by norm_num) (by norm_num) (by norm_num) hC hC hC).choose_spec.1

/-- The graph inverse bound before the moving windows are selected. -/
def wolffDirectGraphH4Constant (M : Type v) (ι : Type u) [Fintype ι] {C : ℝ} (hC : 0 ≤ C)
    (C₀ : ℝ) : ℝ :=
  let B := wolffDirectLocalH4Constant (ι := ι) M hC
  Real.sqrt ((1 + B * (Fintype.card ι : ℝ)) * C₀ ^ 2 + B)

set_option linter.defProp false in
/-- Attach all direct local interior H⁴ reads to the same physical
L² inverse. -/
def exists_physicalLpChartGraph_H4_rightInverse
    {M : Type v} [MeasurableSpace M] (ν : Measure M)
    (Ω U : ι → Opens E) (K : ι → Set E) {δ h C C₀ : ℝ}
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hK : ∀ i, IsCompact (K i)) (hΩK : ∀ i, (Ω i : Set E) ⊆ K i)
    (hMargin : ∀ i q, q ∈ K i → closedBall q δ ⊆ U i)
    (hh : 0 < h) (h₁ : h ≤ 1) (hhδ : 2*h ≤ δ)
    (J : ∀ i, Lp ℝ 2 ν →L[ℝ] ChartValue (Ω i))
    (J₀ : ∀ i, Lp ℝ 2 ν →L[ℝ] ChartValue (U i))
    (T₀ : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)
    (A : ι → E → G →L[ℝ] E) (b : ι → E → E) (d : ι → E → ℝ)
    (hT₀ : ‖T₀‖ ≤ C₀ / h)
    (hJ₀ : ∀ i v, ‖J₀ i v‖ ≤ ‖v‖)
    (hRead : ∀ i v, (J i v : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] (J₀ i v : E → ℝ))
    (hLocal : ∀ i q, q ∈ K i → ballOpens q (2*h) ≤ U i →
      LocalRescaledDriftBounds 3 (1/2) (3/2) C C C C C
        (A i ∘ affineDilation q h) (fun y => h • b i (affineDilation q h y))
        (fun y => h^2 * d i (affineDilation q h y)))
    (hTest : ∀ (F : ChartSobolevGraph U 2 J₀) i q, q ∈ K i → ballOpens q (2*h) ≤ U i →
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ballOpens q (2*h) →
      (∫ x in ballOpens q (2*h), J₀ i (T₀ F.val.1) x *
        (h^2 * divergenceTestExpression (A i) (b i) (d i) φ x)) =
        ∫ x in ballOpens q (2*h), Wkp.value 2 (F.val.2 i) x * φ x) :=
  let hEst := @exists_directChartGraph_H4_localReads_uniform.{u,v} ι 3 (1/2) (3/2) C C C C C
    (by norm_num) (by norm_num) (by norm_num) hC hC hC
  let hReadout (i : ι) (F : ChartSobolevGraph U 2 J₀) :=
    hEst.choose_spec.2 (Lp ℝ 2 ν) Ω U K hK hΩK hMargin hh hhδ J J₀ T₀ A b d
      hJ₀ hRead hLocal hTest i F
  exists_chartGraph_H4_rightInverse Ω U J J₀ T₀ hh h₁ hC₀
    (wolffDirectLocalH4Constant_nonneg (ι := ι) M hC) hT₀ hReadout

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_physicalLpChartGraph_H4_rightInverse
