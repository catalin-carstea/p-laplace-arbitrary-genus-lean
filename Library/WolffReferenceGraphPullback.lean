import WolffMovingReferenceTransition
import WolffScaledH2GraphPullback
import WolffChartReadTransition

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {M ι : Type*} [MeasurableSpace M] [Fintype ι]

/-- The scaled chart change acts on the graph of the same physical
L² field. Its norm bound is selected before the moving windows. -/
theorem exists_referenceGraph_pullback {L m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (μ : Measure M) {U V : ι → Opens E} {h : ℝ}, 0 < h →
      ∀ (φ : ι → E → E) (rU rV : ι → E → M),
      (∀ i, ScaledH2CoordinateChange h L m C (U i) (V i) (φ i)) →
      (∀ i, EqOn (rU i) (rV i ∘ φ i) (U i)) →
      ∀ (J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (V i))
        (J' : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (U i)),
      (∀ i f, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (V i)] (f : M → ℝ) ∘ rV i) →
      (∀ i f, (J' i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)] (f : M → ℝ) ∘ rU i) →
      ∃ T : ChartSobolevGraph V 2 J →L[ℝ] ChartSobolevGraph U 2 J', ∀ z,
        (T z).val.1 = z.val.1 ∧
        Real.sqrt (chartSobolevGraphNormSq h (T z)) ≤
          K * Real.sqrt (chartSobolevGraphNormSq h z) := by
  obtain ⟨K,hK,hPull⟩ := exists_scaledH2_chartGraph_pullback_uniform (ι := ι) (L := L)
    hm hC
  let K₀ := Real.sqrt K
  refine ⟨K₀,(Real.le_sqrt (by norm_num) (zero_le_one.trans hK)).2 (by simpa using hK),?_⟩
  intro μ U V h hh φ rU rV hφ hR J J' hJ hJ'
  have hEq (i : ι) (f : Lp ℝ 2 μ) :
      (J' i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)] (J i f : E → ℝ) ∘ φ i :=
    chartRead_ae_eq_comp_of_coordinateChange f (rU i) (rV i) (J' i f) (J i f) (φ i)
      (hφ i).smooth (hφ i).injectiveOn (hφ i).mapsTo hm (hφ i).determinant
      (hR i) (hJ' i f) (hJ i f)
  obtain ⟨T,hT⟩ := hPull (Lp ℝ 2 μ) hh φ (fun i => (hφ i).smooth)
    (fun i => (hφ i).injectiveOn) (fun i => (hφ i).mapsTo) (fun i => (hφ i).first)
    (fun i => (hφ i).determinant) (fun i => (hφ i).components) J J' hEq
  exact ⟨T,fun z => ⟨(hT z).1,(hT z).2.2.2.2⟩⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_referenceGraph_pullback
