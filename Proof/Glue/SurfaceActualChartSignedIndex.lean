import SurfaceReferenceDevelopedIndex
import Proof.Glue.SurfacePreferredChartIndexTransport

noncomputable section

open Function Set Filter Bundle TauCeti Metric unitInterval
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "C" => euclideanTwoToComplex

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
/-- A reference weak-chart negative critical index is the signed
index of the actual developed covector on the preferred chart circle.
The result uses the same coordinates and orientation as the global sum. -/
theorem surfaceDevelopingCovector_signedIndex_lt_zero_of_reference_indices
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M) (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (o : Manifold.Orientation HS M (Fin 2))
    (hκo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation κ x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (κ ∘ (c j).coordinates.symm) q).det)
    (f : M → ℝ) (hf : ContMDiff HS IR 1 f)
    (v : ι → E → ℝ)
    (hv : ∀ j, ContDiffOn ℝ 1 (v j) (c j).domain ∧
      EqOn f (v j ∘ (c j).coordinates) ((c j).source ∩ (HS).interior M) ∧
      ∀ q ∈ (c j).domain, chartDifferential (v j) q = 0 →
        HasNegativeChartCriticalIndex ((c j).domain : Set E) (v j) q) :
    let b := surfaceDevelopingCovector κ f
    ∀ x, b x = 0 → ∀ (D : InteriorCoordinateDisk x), D.chart = chartAt H x →
      D.closedDisk ∩ {y | b y = 0} = {x} →
      ∀ (l : Manifold.OrientationLift HS M (Fin 2)), o = Manifold.Orientation.mk l →
      ∀ r, 0 < r → r < D.radius → ∀ (z : Circle) (γ : Path z z),
        (∀ t : I, (γ t : ℂ) = b (surfaceIndexCircle x r t) / ‖b (surfaceIndexCircle x r t)‖) →
        ((l.modelOrientation.signBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
          (l.signAt x x : ℤ)) * circleWinding γ < 0 := by
  intro b x hx D hD hIso l hlo r hr hrD z γ hγ
  have hImm (y : M) : Injective (mfderiv HS (𝓡 2) κ y) := by
    obtain ⟨A,hA,_⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp (hκo y)
    rw [← hA]
    exact A.injective
  have hxI : x ∈ (HS).interior M := D.closedDisk_subset_interior
    (D.openDisk_subset_closedDisk D.center_mem_openDisk)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, (c j).innerSource by rw [hcover]; trivial)
  let d := c j
  have hxS : x ∈ d.source := d.innerSource_subset_source hj
  have hq : d.coordinates x ∈ (d.domain : Set E) := by
    rw [← d.coordinates_image_source_interior (hc j)]
    exact ⟨x,⟨hxS,hxI⟩,rfl⟩
  have hRead : EqOn f (v j ∘ d.coordinates) (d.source ∩ d.coordinates ⁻¹' (d.domain : Set E)) := by
    intro y hy
    have hyq : d.coordinates y ∈ (d.domain : Set E) := hy.2
    rw [← d.coordinates_image_source_interior (hc j)] at hyq
    obtain ⟨w,hw,he⟩ := hyq
    have hs : ∀ y ∈ d.source, y ∈ d.coordinates.source := by
      intro u hu
      simpa only [coordinates,OpenPartialHomeomorph.extend_source] using d.source_subset hu
    exact (hv j).2.1 ⟨hy.1,d.coordinates.injOn (hs w hw.1) (hs y hy.1) he ▸ hw.2⟩
  have hz₀ : chartDifferential (v j) (d.coordinates x) = 0 :=
    (boundaryExtension_covector_eq_zero_iff d (hc j) d.domain.isOpen (hv j).1 hRead ⟨hxS,hq⟩).mpr
      ((surfaceDevelopingCovector_eq_zero_iff κ hImm f x).mp hx)
  have hIdx := (hv j).2.2 _ hq hz₀
  obtain ⟨S,ρ,_,hρ,hρS,F,hFread,hNeg⟩ := exists_negative_reference_developedDirection
    d (hc j) κ hκ hImm (hRef j) f hf (v j) (hv j).1 (hv j).2.1 hIdx
  obtain ⟨R,hR,hT,hTd,hT₀,hQref,hTdet,hTsign⟩ :=
    exists_preferredReference_transition d (hc j) κ hκ o ⟨hxS,hxI⟩ (hκo x) (hRef j _ hq)
  let J := extChartAt HS x
  let Q (z : ℂ) := J.symm (euclideanTwoToComplex.symm (z + C (J x)))
  let T (z : ℂ) := C (d.coordinates (Q z)) - C (d.coordinates x)
  have hTread (z : ℂ) (hz : ‖z‖ < R) (hzS : ‖T z‖ ≤ S) (hz₀ : T z ≠ 0) :
      (F ⟨T z,hzS,hz₀⟩ : ℂ) = b (Q z) / ‖b (Q z)‖ := by
    have hclosed : z ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr hz.le
    have hRead := hFread ⟨T z,hzS,hz₀⟩
    change (F ⟨T z,hzS,hz₀⟩ : ℂ) =
      b (d.coordinates.symm (euclideanTwoToComplex.symm (T z + C (d.coordinates x)))) /
        ‖b (d.coordinates.symm (euclideanTwoToComplex.symm (T z + C (d.coordinates x))))‖ at hRead
    rw [show d.coordinates.symm (euclideanTwoToComplex.symm (T z + C (d.coordinates x))) = Q z from
      hQref z hclosed] at hRead
    exact hRead
  exact preferredChart_signedWinding_lt_zero_of_referenceDirection D hD b
    (continuous_surfaceDevelopingCovector_of_c1 κ hκ hImm hf) hIso
    hR hρ hρS F hNeg T hT hT₀ hTd.hasFDerivAt hTdet hTread _ (hTsign l hlo) hr hrD γ hγ

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingCovector_signedIndex_lt_zero_of_reference_indices
