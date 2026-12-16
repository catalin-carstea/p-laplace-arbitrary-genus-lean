import SurfaceSmoothIntrinsicMetricRead
import WeightedChartPFluxRegularity
import SurfaceJetsFromSmooth

noncomputable section

open Set Function Matrix TopologicalSpace Bundle
open scoped ContDiff Manifold Matrix.Norms.Elementwise

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- A preferred chart at a physical boundary point has the actual
smooth weighted p-matrix as a smooth SPD germ in the closed half-plane.
The same germ is read by every trimming of the preferred chart. -/
theorem exists_actual_weightedMetric_smoothGerm
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    {σ : M → ℝ} (hσ : ContMDiff HS 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (p : ℝ) (e : OpenPartialHomeomorph M H) (he : e ∈ atlas H M)
    {x : M} (hx : x ∈ e.source) :
    ∃ (U : Set ChartPlane) (A : ChartPlane → Mat₂), IsOpen U ∧ (e x).val ∈ U ∧
      ContDiffOn ℝ ∞ A ({q : ChartPlane | 0 ≤ q 0} ∩ U) ∧
      (∀ q ∈ {q : ChartPlane | 0 ≤ q 0} ∩ U, (A q).PosDef) ∧
      ∀ (c : RelativelyCompactSurfaceChart M), c.chart = e →
        A = fun q => weightedPChartMatrix p (σ (c.coordinates.symm q))
          (intrinsicChartPlaneMetric g.toContinuousRiemannianMetric c q) := by
  obtain ⟨d, hd, _, _⟩ := exists_trimmedSurfaceChart e hx
  have hda : d.chart ∈ atlas H M := hd ▸ he
  obtain ⟨U, hU, htarget⟩ := isOpen_induced_iff.1 e.open_target
  have hUtarget : {q : ChartPlane | 0 ≤ q 0} ∩ U ⊆ d.coordinates.target := by
    intro q hq
    have h0 : 0 ≤ q 0 := hq.1
    let y : H := ⟨q, h0⟩
    have hye : y ∈ e.target := htarget ▸ hq.2
    rw [coordinates, OpenPartialHomeomorph.extend_target']
    exact ⟨y, hd.symm ▸ hye, rfl⟩
  have hcoord : ContMDiffOn 𝓘(ℝ, ChartPlane) HS ∞ d.coordinates.symm d.coordinates.target := by
    rw [coordinates, OpenPartialHomeomorph.extend_target']
    exact contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas hda)
  have hσcoord : ContDiffOn ℝ ∞ (σ ∘ d.coordinates.symm) d.coordinates.target :=
    (hσ.comp_contMDiffOn hcoord).contDiffOn
  have hG := contDiffOn_intrinsicChartPlaneMetric_of_smooth g d hda
  have hGpos (q : ChartPlane) (hq : q ∈ d.coordinates.target) :
      (intrinsicChartPlaneMetric g.toContinuousRiemannianMetric d q).PosDef :=
    intrinsicChartMetric_posDef g.toContinuousRiemannianMetric d hda
      (((d.chart.extend_target (I := HS)) ▸ hq).1)
  let A (q : ChartPlane) := weightedPChartMatrix p (σ (d.coordinates.symm q))
    (intrinsicChartPlaneMetric g.toContinuousRiemannianMetric d q)
  refine ⟨U, A, hU, ?_, ?_, ?_, ?_⟩
  · have h := e.map_source hx
    rw [← htarget] at h
    exact h
  · exact (contDiffOn_weightedPChartMatrix hσcoord (fun q _ => hσpos _) hG hGpos).mono hUtarget
  · exact fun q hq => weightedPChartMatrix_posDef p (hσpos _) (hGpos q (hUtarget hq))
  · intro c hc
    have heq : d.chart = c.chart := hd.trans hc.symm
    unfold A intrinsicChartPlaneMetric intrinsicChartMetric intrinsicInverseChartDeriv coordinates
    rw [heq]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_actual_weightedMetric_smoothGerm
