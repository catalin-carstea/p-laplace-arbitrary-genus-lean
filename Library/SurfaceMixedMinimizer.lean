import SurfaceEnergyRepresentation
import AtlasExponent
import MixedMinimizerFiber

open MeasureTheory NormedSpace Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
open scoped Classical
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)

local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "Vq" => SobolevChartFamily.compatibleSubmodule (p := q) a hqTop
local notation "Xq" => BoundaryTraceSpace (p := q) c hc
local notation "Tq" => surfaceBoundaryTraceL c hc horient hq hqTop

include hp hinner root hroot in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option backward.isDefEq.respectTransparency false in
/-- For two positive surface weights, the sum of the two bulk energies
has a unique minimum on each trace fiber at the larger exponent. -/
theorem existsUnique_surfaceMixedEnergy_traceFiber
    (g : SurfaceMetricInCharts c) (σp σq : M → ℝ)
    (hσp : Continuous σp) (hσq : Continuous σq)
    (hposp : ∀ x, 0 < σp x) (hposq : ∀ x, 0 < σq x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (f : Xq) :
    let partP := surfaceWeightedPartition c hc horient g σp ρ hρ
    let partQ := surfaceWeightedPartition c hc horient g σq ρ hρ
    let _ : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
      fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
    let J : Vq →L[ℝ] Vp := (a).compatibleExponent hpTop hqTop hpq
    let EP (u : Vp) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      partP.weighted i x * SobolevChartFamily.chartEnergyDensity (partP.metric i) (u.1 i) x
    let EQ (u : Vq) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      partQ.weighted i x * SobolevChartFamily.chartEnergyDensity (partQ.metric i) (u.1 i) x
    let E (u : Vq) := EQ u + EP (J u)
    ∃! u : Vq, Tq u = f ∧ ∀ v : Vq, Tq v = f → E u ≤ E v := by
  intro partP partQ inst J EP EQ E
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  obtain ⟨A, C, hEQ, hA⟩ := exists_surfaceEnergy_normRepresentation hq hqTop c hc horient
    hinner root hroot g σq hσq hposq ρ hρ
  obtain ⟨B, _, hEP, _⟩ := exists_surfaceEnergy_normRepresentation hp hpTop c hc horient
    hinner root hroot g σp hσp hposp ρ hρ
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL c hc horient hq hqTop hinner
  let : CompleteSpace Vq := (a).completeSpace_compatibleSubmodule hqTop
  let H := Lp ChartPlane q (FiniteLpEmbedding.chartSum (a).chartMeasure)
  have hRef : Function.Surjective (inclusionInDoubleDual ℝ H) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual hq hqTop
  let : UniformConvexSpace H := MeasureTheory.Lp.uniformConvexSpace hq hqTop
  have hpreal : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hpTop hp.le
  have hqreal : 1 < q.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hqTop hq
  have hrep (v : Vq) : E v = ‖A v‖ ^ q.toReal / q.toReal +
      ‖(B.comp J) v‖ ^ p.toReal / p.toReal := by
    change EQ v + EP (J v) = _
    exact congrArg₂ (· + ·) (hEQ v) (hEP (J v))
  rw [show E = (fun v : Vq => ‖A v‖ ^ q.toReal / q.toReal +
    ‖(B.comp J) v‖ ^ p.toReal / p.toReal) from funext hrep]
  exact existsUnique_minimizer_mixed_gradient_on_fiber hRef Tq f (R f) (hR f)
    A (B.comp J) hA hqreal hpreal

end PLaplaceGenus

#print axioms PLaplaceGenus.existsUnique_surfaceMixedEnergy_traceFiber
