import SurfaceActualExactSignedIndex
import Proof.SurfaceCriticalCounting
import SurfaceCommonTraceNoncriticalConsumer

noncomputable section

set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false

open Bundle Filter Function Set Topology TopologicalSpace TauCeti unitInterval
open scoped ContDiff Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => ChartPlane
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The global developed covector is continuous, is C² at nonzero interior
points, and has finitely many zeros with strictly negative actual indices.
The global scalar and reference chart values are the same representatives. -/
theorem exists_surfaceWindingIndexData
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M) (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (o : Manifold.Orientation HS M (Fin 2))
    (hκo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation κ x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (κ ∘ (c j).coordinates.symm) q).det)
    (f : M → ℝ) (hf : ContMDiff HS IR 1 f)
    (hOff : ContMDiffOn HS IR 3 f {x | x ∈ (HS).interior M ∧ mfderiv HS IR f x ≠ 0})
    (hB : ∀ x ∈ (HS).boundary M, mfderiv HS IR f x ≠ 0)
    (v : ι → E → ℝ)
    (hv : ∀ j, ContDiffOn ℝ 1 (v j) (c j).domain ∧
      EqOn f (v j ∘ (c j).coordinates) ((c j).source ∩ (HS).interior M) ∧
      ∀ q ∈ (c j).domain, chartDifferential (v j) q = 0 →
        HasNegativeChartCriticalIndex ((c j).domain : Set E) (v j) q) :
    let F := surfaceDevelopingCovector κ f
    Continuous F ∧ {x | F x = 0}.Finite ∧ {x | F x = 0} ⊆ (HS).interior M ∧
    (∀ x ∈ (HS).interior M, F x ≠ 0 → ContMDiffAt HS 𝓘(ℝ,ℂ) 2 F x) ∧
    ∃ index : M → ℤ, (∀ x, F x = 0 → index x < 0) ∧
      ∀ x, F x = 0 → ∀ (D : InteriorCoordinateDisk x), D.chart = chartAt H x →
      D.closedDisk ∩ {y | F y = 0} = {x} →
      ∀ l : Manifold.OrientationLift HS M (Fin 2), o = Manifold.Orientation.mk l →
      ∀ r, 0 < r → r < D.radius → ∀ (z : Circle) (γ : Path z z),
      (∀ t : I, (γ t : ℂ) = F (surfaceIndexCircle x r t) / ‖F (surfaceIndexCircle x r t)‖) →
        ((_root_.Orientation.signBasis l.modelOrientation
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) * (l.signAt x x : ℤ)) * circleWinding γ = index x := by
  classical
  intro F
  have hImm (x : M) := (hκo x).isInvertible_mfderiv.injective
  have hZero (x : M) := surfaceDevelopingCovector_eq_zero_iff κ hImm f x
  have hF := continuous_surfaceDevelopingCovector_of_c1 κ hκ hImm hf
  have hInt : {x | F x = 0} ⊆ (HS).interior M := by
    intro x hx
    have hn : x ∉ (HS).boundary M := fun h => hB x h ((hZero x).mp hx)
    simpa only [← mem_compl_iff,ModelWithCorners.compl_boundary] using hn
  have hReg (x : M) (hx : x ∈ (HS).interior M) (hn : F x ≠ 0) :
      ContMDiffAt HS 𝓘(ℝ,ℂ) 2 F x := by
    let O := {y | y ∈ (HS).interior M ∧ F y ≠ 0}
    have hO : IsOpen O := ((HS).isOpen_interior (n := ∞) (by simp)).inter (isOpen_ne_fun hF continuous_const)
    have hOff' : ContMDiffOn HS IR 3 f O := hOff.mono (fun y hy => ⟨hy.1,(hZero y).not.mp hy.2⟩)
    exact contMDiffAt_surfaceDevelopingCovector_nat κ hκ hImm (n := 2)
      ((hOff' x ⟨hx,hn⟩).contMDiffAt (hO.mem_nhds ⟨hx,hn⟩))
  have hIso (x : M) (hx : F x = 0) : ∀ᶠ y in 𝓝 x, F y = 0 → y = x := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, (c j).innerSource by rw [hcover]; trivial)
    have hs := (c j).innerSource_subset_source hj
    have hq : (c j).coordinates x ∈ ((c j).domain : Set E) := by
      rw [← (c j).coordinates_image_source_interior (hc j)]
      exact ⟨x,⟨hs,hInt hx⟩,rfl⟩
    have hqRead : EqOn f (v j ∘ (c j).coordinates)
        ((c j).source ∩ (c j).coordinates ⁻¹' (c j).domain) := by
      intro y hy
      have hyq : (c j).coordinates y ∈ ((c j).domain : Set E) := hy.2
      rw [← (c j).coordinates_image_source_interior (hc j)] at hyq
      obtain ⟨z,hz,hzy⟩ := hyq
      have hs' : ∀ y ∈ (c j).source, y ∈ (c j).coordinates.source := by
        intro w hw
        simpa only [coordinates,OpenPartialHomeomorph.extend_source] using (c j).source_subset hw
      have he := (c j).coordinates.injOn (hs' z hz.1) (hs' y hy.1) hzy
      exact (hv j).2.1 ⟨hy.1,he ▸ hz.2⟩
    have hv0 := (boundaryExtension_covector_eq_zero_iff (c j) (hc j) (c j).domain.isOpen
      (hv j).1 hqRead ⟨hs,hq⟩).mpr ((hZero x).mp hx)
    filter_upwards [isolated_differential_zero_of_reference_index (c j) (hc j) f (v j)
      (hv j).1 (hv j).2.1 ⟨hs,hInt hx⟩ ((hv j).2.2 _ hq hv0)] with y hy hy0
    exact hy ((hZero y).mp hy0)
  have hFin := finite_criticalSet_of_isolated hF (fun x hx => by
    obtain ⟨U,hSub,hU,hxU⟩ := mem_nhds_iff.mp (hIso x hx)
    refine ⟨U,hU,?_⟩
    ext y
    constructor
    · exact fun hy => hSub hy.1 hy.2
    · rintro rfl
      exact ⟨hxU,hx⟩)
  have hIndex := surfaceDevelopingCovector_exists_negative_signedIndex_of_reference_indices
    c hc hcover κ hκ o hκo hRef f hf v hv
  let index (x : M) := if h : F x = 0 then (hIndex x h (hInt h)).choose else 0
  refine ⟨hF,hFin,hInt,hReg,index,?_,?_⟩
  · intro x hx
    rw [show index x = (hIndex x hx (hInt hx)).choose by simp [index,hx]]
    exact (hIndex x hx (hInt hx)).choose_spec.1
  · intro x hx D hD hDzero l hl r hr hrD z γ hγ
    rw [show index x = (hIndex x hx (hInt hx)).choose by simp [index,hx]]
    exact (hIndex x hx (hInt hx)).choose_spec.2 D hD hDzero l hl r hr hrD z γ hγ

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceWindingIndexData
