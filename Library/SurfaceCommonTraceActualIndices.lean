import SurfaceAllPConnectedInteriorCriticalIndices
import SurfaceBoundaryIntrinsicCovector

noncomputable section

open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology Gradient Matrix.Norms.Elementwise

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := ENNReal.ofReal p) a ENNReal.ofReal_ne_top
local notation "T" => surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 230000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transfer the connected-interior index dichotomy to the same global
C¹ function that reads the weak solution up to the boundary. An interior
noncritical seed excludes the flat branch. -/
theorem surfaceWeakPChart_globalC1_offCritical_and_negative_indices
    (hinner : (⋃ j, (c j).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (u : V)
    (hweak : let part := surfaceWeightedPartition c hc ho g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (hA : ∀ j, ContDiffOn ℝ 3
      (fun q => weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q)) (c j).domain)
    (F : M → ℝ) (hF : ContMDiff HS IR 1 F)
    (hRead : ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
      F ∘ (c i).coordinates.symm)
    {x₀ : M} (hx₀ : x₀ ∈ (HS).interior M) (hNC : mfderiv HS IR F x₀ ≠ 0) :
    ContMDiffOn HS IR 3 F {x | x ∈ (HS).interior M ∧ mfderiv HS IR F x ≠ 0} ∧
    ∃ v : ι → E → ℝ, ∀ j,
      ContDiffOn ℝ 1 (v j) (c j).domain ∧
      EqOn F (v j ∘ (c j).coordinates) ((c j).source ∩ (HS).interior M) ∧
      ∀ q ∈ (c j).domain, chartDifferential (v j) q = 0 →
        HasNegativeChartCriticalIndex ((c j).domain : Set E) (v j) q := by
  obtain ⟨G,v,_,hG₃,hGv,hV,hAlt⟩ :=
    surfaceWeakPChart_exists_connected_interior_regular_and_critical_indices
      hc ho hinner hp g σ hσ hσpos ρ hρ u hweak hA
  have hSame (j : ι) : EqOn (F ∘ (c j).coordinates.symm) (v j) (c j).domain := by
    have hAE : F ∘ (c j).coordinates.symm =ᵐ[volume.restrict ((c j).domain : Set E)] v j :=
      (hRead j).symm.trans (hV j).2.1
    have hcRead : ContinuousOn (F ∘ (c j).coordinates.symm) (c j).domain :=
      hF.continuous.comp_continuousOn ((c j).continuousOn_coordinateClosure_inverse.mono
        ((c j).domain_subset_coordinateClosure (hc j)))
    exact Measure.eqOn_open_of_ae_eq hAE (c j).domain.isOpen hcRead (hV j).1.continuousOn
  have hFv (j : ι) : EqOn F (v j ∘ (c j).coordinates) ((c j).source ∩ (HS).interior M) := by
    intro x hx
    have hq : (c j).coordinates x ∈ ((c j).domain : Set E) := by
      rw [← (c j).coordinates_image_source_interior (hc j)]
      exact ⟨x,hx,rfl⟩
    have hs : x ∈ (c j).coordinates.source := by
      simpa only [coordinates,OpenPartialHomeomorph.extend_source] using (c j).source_subset hx.1
    have h := hSame j hq
    rwa [Function.comp_apply,(c j).coordinates.left_inv hs] at h
  have hFG : EqOn F G ((HS).interior M) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ i, (c i).innerSource by rw [hinner]; trivial)
    have hs := (c j).innerSource_subset_source hj
    exact (hFv j ⟨hs,hx⟩).trans (hGv j ⟨hs,hx⟩).symm
  have hOften (x : M) (hx : x ∈ (HS).interior M) : F =ᶠ[𝓝 x] G :=
    hFG.eventuallyEq_of_mem (((HS).isOpen_interior (n := ∞) (by simp)).mem_nhds hx)
  refine ⟨(hG₃.mono ?_).congr (fun x hx => hFG hx.1), v,?_⟩
  · intro x hx
    exact ⟨hx.1,fun hn => hx.2 (((hOften x hx.1).mfderiv_eq (I := HS) (I' := IR)).trans hn)⟩
  · have hIndices : ∀ j q, q ∈ (c j).domain → chartDifferential (v j) q = 0 →
        HasNegativeChartCriticalIndex ((c j).domain : Set E) (v j) q := by
      rcases hAlt with hFlat | hNeg
      · exfalso
        obtain ⟨j,hj⟩ := mem_iUnion.mp (show x₀ ∈ ⋃ i, (c i).innerSource by rw [hinner]; trivial)
        have hs := (c j).innerSource_subset_source hj
        have hq : (c j).coordinates x₀ ∈ ((c j).domain : Set E) := by
          rw [← (c j).coordinates_image_source_interior (hc j)]
          exact ⟨x₀,⟨hs,hx₀⟩,rfl⟩
        have he : EqOn F (v j ∘ (c j).coordinates) ((c j).source ∩ (c j).coordinates ⁻¹' (c j).domain) := by
          intro x hx
          have hi : x ∈ (HS).interior M := by
            have h := (show (c j).coordinates x ∈ ((c j).domain : Set E) from hx.2)
            rw [← (c j).coordinates_image_source_interior (hc j)] at h
            obtain ⟨y,hy,he⟩ := h
            have hs' : ∀ z ∈ (c j).source, z ∈ (c j).coordinates.source := by
              intro z hz
              simpa only [coordinates,OpenPartialHomeomorph.extend_source] using (c j).source_subset hz
            exact ((c j).coordinates.injOn (hs' y hy.1) (hs' x hx.1) he) ▸ hy.2
          exact hFv j ⟨hx.1,hi⟩
        exact hNC ((boundaryExtension_covector_eq_zero_iff (c j) (hc j) (c j).domain.isOpen
          (hV j).1 he ⟨hs,hq⟩).mp (hFlat j _ hq))
      · exact hNeg
    exact fun j => ⟨(hV j).1,hFv j,hIndices j⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceWeakPChart_globalC1_offCritical_and_negative_indices
