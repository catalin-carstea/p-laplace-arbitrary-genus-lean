import AtlasQuadraticDensityTransport

open Filter MeasureTheory Set Matrix TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal BigOperators

noncomputable section

namespace PLaplaceGenus

namespace SobolevChartFamily

variable {ι : Type*} (a : SobolevChartFamily ι)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_ne_top

/-- Unweighted weak-gradient conductivity cost, also defined at the raw
critical set. -/
def rawConductivityCost (G : ι → ChartPlane → Mat₂) (u : Vp) (z : V₂)
    (i : ι) (q : ChartPlane) : ℝ :=
  WithLp.ofLp (W1p.gradient (z.val i) q) ⬝ᵥ
    conductivity p.toReal (G i q) (WithLp.ofLp (W1p.gradient (u.val i) q)) *ᵥ
    WithLp.ofLp (W1p.gradient (z.val i) q)

set_option maxHeartbeats 1500000 in
/-- The raw cost transforms with the inverse determinant, even where the
background gradient vanishes. -/
theorem rawConductivityCost_overlap [Fintype ι] (part : a.WeightedPartition) (u : Vp) (z : V₂)
    (i j : ι) :
    let φ := a.transition i j
    ∀ᵐ x ∂volume.restrict (a.overlapSource i j : Set ChartPlane),
      a.rawConductivityCost hpTop part.metric u z j (φ.toFun x) =
        (φ.jacobianMatrix x).det⁻¹ * a.rawConductivityCost hpTop part.metric u z i x := by
  intro φ
  filter_upwards [a.gradient_coordinates_of_compatible hpTop u i j,
    a.gradient_coordinates_of_compatible two_ne_top z i j, part.metric_overlap i j,
    ae_restrict_mem (a.overlapSource i j).isOpen.measurableSet] with q hu hz hG hq
  have hdet : 0 < (φ.jacobianMatrix q).det := by
    rw [φ.jacobianMatrix_det]
    exact φ.jacobianLower_pos.trans_le (φ.jacobian_bound q hq)
  unfold rawConductivityCost
  rw [hG, hu, hz]
  exact conductivity_quadratic_change_coordinates _ _ _ _ _ hdet

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The full unpartitioned raw chart conductivity cost of every admissible
variation is integrable and bounded above by its global singular
conductivity energy. If the variation gradient is supported in the chart,
the two costs coincide. -/
theorem chartConductivityCost_le_energy [Fintype ι] (hp : 1 < p.toReal) (hne₂ : p.toReal ≠ 2)
    (part : a.WeightedPartition) (u : Vp) (z : V₂)
    (hWeight : ∀ i, ∀ᵐ q ∂a.chartMeasure i, 0 ≤ part.weighted i q)
    (hMetric : ∀ i, ∀ᵐ q ∂a.chartMeasure i, (part.metric i q).PosDef)
    (hI : ∀ i, Integrable (a.singularChartDensity hpTop part u z i) (a.chartMeasure i))
    (i : ι) :
    let F := a.rawConductivityCost hpTop part.metric u z
    let E := ∑ j, ∫ x, a.singularChartDensity hpTop part u z j x ∂a.chartMeasure j
    let J := ∫ x, part.original i x * F i x ∂a.chartMeasure i
    Integrable (fun x => part.original i x * F i x) (a.chartMeasure i) ∧ J ≤ E ∧
      ((∀ j, ∀ᵐ x ∂a.chartMeasure j,
        x ∉ (a.overlapTarget i j : Set ChartPlane) → W1p.gradient (z.val j) x = 0) → J = E) := by
  intro F E J
  have hN (j : ι) : ∀ᵐ x ∂a.chartMeasure j, 0 ≤ part.weighted j x * F j x := by
    filter_upwards [hWeight j, hMetric j] with x hw hG
    apply mul_nonneg hw
    let v := WithLp.ofLp (W1p.gradient (u.val j) x)
    let w := WithLp.ofLp (W1p.gradient (z.val j) x)
    change 0 ≤ w ⬝ᵥ conductivity p.toReal (part.metric j x) v *ᵥ w
    by_cases hv : v = 0
    · rw [hv, conductivity_zero_of_exponent_ne_two hne₂, zero_mulVec, dotProduct_zero]
    · exact (conductivity_posDef hp hG hv).posSemidef.dotProduct_mulVec_nonneg _
  obtain ⟨hJ, hlo, heq⟩ := a.chart_density_le_sum_weighted part F
    (a.rawConductivityCost_overlap hpTop part u z) hI hN i
  refine ⟨hJ, hlo, ?_⟩
  intro hs
  apply heq
  intro j
  filter_upwards [hs j] with q hq hn
  have hz : W1p.gradient (z.val j) q = 0 := hq hn
  simp [F, rawConductivityCost, hz]

theorem singularChartCost_le_energy [Fintype ι] (hp : 1 < p.toReal) (hp₂ : p.toReal < 2)
    (part : a.WeightedPartition) (u : Vp) (z : V₂)
    (hWeight : ∀ i, ∀ᵐ q ∂a.chartMeasure i, 0 ≤ part.weighted i q)
    (hMetric : ∀ i, ∀ᵐ q ∂a.chartMeasure i, (part.metric i q).PosDef)
    (hI : ∀ i, Integrable (a.singularChartDensity hpTop part u z i) (a.chartMeasure i))
    (i : ι) :
    let F := a.rawConductivityCost hpTop part.metric u z
    let E := ∑ j, ∫ x, a.singularChartDensity hpTop part u z j x ∂a.chartMeasure j
    let J := ∫ x, part.original i x * F i x ∂a.chartMeasure i
    Integrable (fun x => part.original i x * F i x) (a.chartMeasure i) ∧ J ≤ E ∧
      ((∀ j, ∀ᵐ x ∂a.chartMeasure j,
        x ∉ (a.overlapTarget i j : Set ChartPlane) → W1p.gradient (z.val j) x = 0) → J = E) :=
  a.chartConductivityCost_le_energy hpTop hp (ne_of_lt hp₂) part u z hWeight hMetric hI i

end SobolevChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.SobolevChartFamily.singularChartCost_le_energy
