import SurfaceInteriorAmbientExtension
import WolffSurfaceTransposeChartRead

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Manifold ContDiff Topology Distributions

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

/-- Lift a compact smooth test on an adapted interior chart to the
ambient surface test space. The support remains inside the physical
sheet corresponding to its chart support. -/
theorem exists_surfaceCompactSmoothTests_developing_chart_lift
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {O : Opens ChartPlane} {D U : Set M}
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hO : O ≤ c.domain) (hU : c.coordinates.symm '' (O : Set ChartPlane) ⊆ D ∩ U)
    (φ : 𝓓(O, ℝ)) :
    ∃ f : SurfaceCompactSmoothTests D, tsupport f.val ⊆ U ∧
      EqOn (f.val ∘ c.coordinates.symm) (φ : ChartPlane → ℝ) c.domain := by
  let φ₀ : ChartPlane → ℝ := φ
  let f := c.source.indicator (φ₀ ∘ c.coordinates)
  have hφs : tsupport φ₀ ⊆ c.domain := φ.tsupport_subset.trans hO
  obtain ⟨hf, hfc, _⟩ := c.smooth_interior_ambientExtension hc φ.contDiff
    (fun _ h => (hφs h).1) (fun _ h => (hφs h).2)
  have ht : (c.domain : Set ChartPlane) ⊆ c.coordinates.target := by
    intro x hx
    obtain ⟨y, ⟨hy, _⟩, rfl⟩ := (c.coordinates_image_source_interior hc ▸ hx)
    apply c.coordinates.map_source
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.source_subset hy
  have hK : IsCompact (c.coordinates.symm '' tsupport φ₀) :=
    φ.hasCompactSupport.image_of_continuousOn
      (c.chart.continuousOn_extend_symm.mono (hφs.trans ht))
  have hfs : tsupport f ⊆ c.coordinates.symm '' tsupport φ₀ := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    change f x ≠ 0 at hx
    have hsrc : x ∈ c.source := by
      by_contra hout
      exact hx (indicator_of_notMem hout _)
    have hxs : x ∈ c.coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.source_subset hsrc
    refine ⟨c.coordinates x, subset_tsupport _ ?_, c.coordinates.left_inv hxs⟩
    rwa [show f x = φ₀ (c.coordinates x) from indicator_of_mem hsrc _] at hx
  have hF : tsupport f ⊆ D ∩ U := hfs.trans ((image_mono φ.tsupport_subset).trans hU)
  refine ⟨⟨f, hf, hfc, fun _ hx => (hF hx).1⟩, fun _ hx => (hF hx).2, ?_⟩
  intro x hx
  obtain ⟨y, ⟨hy, _⟩, rfl⟩ := (c.coordinates_image_source_interior hc ▸ hx)
  have hys : y ∈ c.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.source_subset hy
  change f (c.coordinates.symm (c.coordinates y)) = φ₀ (c.coordinates y)
  rw [c.coordinates.left_inv hys]
  exact indicator_of_mem hy _

#print axioms exists_surfaceCompactSmoothTests_developing_chart_lift
end PLaplaceGenus.Wolff
