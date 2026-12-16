import SurfaceCommonTraceDevelopedField
import SurfaceCommonTraceActualIndices
import SurfaceInteriorConnected

noncomputable section

open Bundle Set Function Filter TauCeti Complex unitInterval Metric
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => ChartPlane
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  [PreconnectedSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
variable {ι : Type*} {c : ι → RelativelyCompactSurfaceChart M}

local instance : IsManifold 𝓘(ℝ, E₁) ∞ ((HS).boundary M) := isManifold_boundary M

set_option maxHeartbeats 4500000 in
omit [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [PreconnectedSpace M] in
/-- An isolated critical zero in a reference PDE chart is an isolated
zero of the same intrinsic differential. -/
theorem isolated_differential_zero_of_reference_index
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M)
    (F : M → ℝ) (v : E → ℝ) (hv : ContDiffOn ℝ 1 v c.domain)
    (hFv : EqOn F (v ∘ c.coordinates) (c.source ∩ (HS).interior M))
    {x : M} (hx : x ∈ c.source ∩ (HS).interior M)
    (hIndex : HasNegativeChartCriticalIndex ((c.domain : Set E)) v (c.coordinates x)) :
    ∀ᶠ y in 𝓝 x, mfderiv HS IR F y = 0 → y = x := by
  obtain ⟨m,hm,r,hr,hrD,hIso,_⟩ := hIndex
  have hs (y : M) (hy : y ∈ c.source) : y ∈ c.coordinates.source := by
    simpa only [coordinates,OpenPartialHomeomorph.extend_source] using c.source_subset hy
  have hEq : EqOn F (v ∘ c.coordinates) (c.source ∩ c.coordinates ⁻¹' (c.domain : Set E)) := by
    intro y hy
    have hq := hy.2
    change c.coordinates y ∈ (c.domain : Set E) at hq
    rw [← c.coordinates_image_source_interior hc] at hq
    obtain ⟨z,hz,hzy⟩ := hq
    have he := c.coordinates.injOn (hs z hz.1) (hs y hy.1) hzy
    exact hFv ⟨hy.1,he ▸ hz.2⟩
  have hcont : ContinuousAt c.coordinates x :=
    ((c.chart.continuousOn_extend («I» := HS)).mono hs).continuousAt (c.isOpen_source.mem_nhds hx.1)
  filter_upwards [c.isOpen_source.mem_nhds hx.1,
    hcont.preimage_mem_nhds (Metric.ball_mem_nhds (c.coordinates x) hr)] with y hy hyv hDy
  have hyR : c.coordinates y ∈ closedBall (c.coordinates x) r :=
    ball_subset_closedBall (show c.coordinates y ∈ ball (c.coordinates x) r from hyv)
  have hyQ : c.coordinates y ∈ (c.domain : Set E) := hrD hyR
  have hv0 := (boundaryExtension_covector_eq_zero_iff c hc c.domain.isOpen hv hEq ⟨hy,hyQ⟩).2 hDy
  exact c.coordinates.injOn (hs y hy) (hs x hx.1) ((hIso _ hyR).mp hv0)

omit [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [PreconnectedSpace M] in
/-- Nonvanishing at one boundary point of a continuous developed
differential supplies an interior seed for the connected dichotomy. -/
theorem exists_interior_developingCovector_ne_zero
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS (𝓡 2) κ x))
    (F : M → ℝ) (hF : ContMDiff HS IR 1 F) {x : M}
    (hx : mfderiv HS IR F x ≠ 0) :
    ∃ y ∈ (HS).interior M, mfderiv HS IR F y ≠ 0 := by
  let b := surfaceDevelopingCovector κ F
  have hb := continuous_surfaceDevelopingCovector_of_c1 κ hκ hImm hF
  have hbx : b x ≠ 0 := (surfaceDevelopingCovector_eq_zero_iff κ hImm F x).not.mpr hx
  have hc : x ∈ closure ((HS).interior M) := dense_manifoldInterior («I» := HS) x
  obtain ⟨y,hyO,hyI⟩ := (_root_.mem_closure_iff.mp hc) {y | b y ≠ 0}
    (isOpen_ne_fun hb continuous_const) hbx
  exact ⟨y,hyI,(surfaceDevelopingCovector_eq_zero_iff κ hImm F y).not.mp hyO⟩

set_option maxHeartbeats 6200000 in
/-- The boundary differential segment and actual interior chart indices
transfer noncriticality through the signed sum. The remaining topology
input is the signed local reading of those chart indices on the
preferred disks. -/
theorem surfaceCommonTrace_noncritical_of_actual_indices_and_signed_read
    (hc : ∀ i, (c i).chart ∈ atlas H M) (hinner : (⋃ i, (c i).innerSource) = univ)
    (o : Manifold.Orientation HS M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((HS).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS (𝓡 2) κ x))
    (F₀ F₁ : M → ℝ) (hF₀ : ContMDiff HS IR 1 F₀) (hF₁ : ContMDiff HS IR 1 F₁)
    (hF₀reg : ContMDiffOn HS IR 3 F₀ ((HS).interior M))
    (hF₁reg : ContMDiffOn HS IR 3 F₁ {x | x ∈ (HS).interior M ∧ mfderiv HS IR F₁ x ≠ 0})
    (hF₀nc : ∀ x, mfderiv HS IR F₀ x ≠ 0)
    (v : ι → E → ℝ)
    (hv : ∀ j, ContDiffOn ℝ 1 (v j) (c j).domain ∧
      EqOn F₁ (v j ∘ (c j).coordinates) ((c j).source ∩ (HS).interior M) ∧
      ∀ q ∈ (c j).domain, chartDifferential (v j) q = 0 →
        HasNegativeChartCriticalIndex ((c j).domain : Set E) (v j) q)
    (hSeg : ∀ x ∈ (HS).boundary M, ∀ t ∈ Icc (0 : ℝ) 1,
      let A : E →L[ℝ] ℝ := mfderiv HS IR F₀ x
      let B : E →L[ℝ] ℝ := mfderiv HS IR F₁ x
      (1-t) • A + t • B ≠ 0)
    (hIndex : let b := surfaceDevelopingCovector κ F₁
      ∀ x, b x = 0 → ∀ (D : InteriorCoordinateDisk x), D.chart = chartAt H x →
      D.closedDisk ∩ {y | b y = 0} = {x} →
      ∀ (l : Manifold.OrientationLift HS M (Fin 2)), o = Manifold.Orientation.mk l →
      ∀ r, 0 < r → r < D.radius → ∀ (z : Circle) (γ : Path z z),
        (∀ t : I, (γ t : ℂ) = b (surfaceIndexCircle x r t) / ‖b (surfaceIndexCircle x r t)‖) →
        ((l.modelOrientation.signBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
          (l.signAt x x : ℤ)) * circleWinding γ < 0)
    (hB : ((HS).boundary M).Nonempty) :
    ∀ x, mfderiv HS IR F₁ x ≠ 0 := by
  let a := surfaceDevelopingCovector κ F₀
  let b := surfaceDevelopingCovector κ F₁
  have ha := continuous_surfaceDevelopingCovector_of_c1 κ hκ hImm hF₀
  have hb := continuous_surfaceDevelopingCovector_of_c1 κ hκ hImm hF₁
  have hza (x : M) := surfaceDevelopingCovector_eq_zero_iff κ hImm F₀ x
  have hzb (x : M) := surfaceDevelopingCovector_eq_zero_iff κ hImm F₁ x
  have hOpen : IsOpen ((HS).interior M) := (HS).isOpen_interior (n := ∞) (by simp)
  have hra (x : M) (hx : x ∈ (HS).interior M) (_ : a x ≠ 0) :
      ContMDiffAt HS 𝓘(ℝ, ℂ) 2 a x :=
    contMDiffAt_surfaceDevelopingCovector_nat κ hκ hImm (n := 2)
      ((hF₀reg x hx).contMDiffAt (hOpen.mem_nhds hx))
  have hrb (x : M) (hx : x ∈ (HS).interior M) (hbx : b x ≠ 0) :
      ContMDiffAt HS 𝓘(ℝ, ℂ) 2 b x := by
    have hOn : IsOpen {x | x ∈ (HS).interior M ∧ b x ≠ 0} := hOpen.inter (isOpen_ne_fun hb continuous_const)
    have he : {x | x ∈ (HS).interior M ∧ mfderiv HS IR F₁ x ≠ 0} =
        {x | x ∈ (HS).interior M ∧ b x ≠ 0} := Set.ext fun z => and_congr_right fun _ => (hzb z).not.symm
    rw [he] at hF₁reg
    exact contMDiffAt_surfaceDevelopingCovector_nat κ hκ hImm (n := 2)
      ((hF₁reg x ⟨hx,hbx⟩).contMDiffAt (hOn.mem_nhds ⟨hx,hbx⟩))
  have hBoundary (x : M) (hx : x ∈ (HS).boundary M) (t : I) :
      a x + (t : ℝ) • (b x - a x) ≠ 0 :=
    surfaceDevelopingCovector_segment_ne_zero κ hImm F₀ F₁ x t
      (hF₀.mdifferentiableAt one_ne_zero) (hF₁.mdifferentiableAt one_ne_zero) (hSeg x hx t t.property)
  obtain ⟨y,hy⟩ := hB
  have hyB : b y ≠ 0 := by
    simpa [sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using hBoundary y hy 1
  obtain ⟨x₀,hx₀,hb₀⟩ := exists_interior_developingCovector_ne_zero κ hκ hImm F₁ hF₁
    ((hzb y).not.mp hyB)
  have hiso (x : M) (hx : x ∈ (HS).interior M) (hx0 : b x = 0) :
      ∀ᶠ y in 𝓝 x, b y = 0 → y = x := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, (c j).innerSource by rw [hinner]; trivial)
    have hs := (c j).innerSource_subset_source hj
    have hq : (c j).coordinates x ∈ ((c j).domain : Set E) := by
      rw [← (c j).coordinates_image_source_interior (hc j)]
      exact ⟨x,⟨hs,hx⟩,rfl⟩
    have hqRead : EqOn F₁ (v j ∘ (c j).coordinates)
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
      (hv j).1 hqRead ⟨hs,hq⟩).mpr ((hzb x).mp hx0)
    filter_upwards [isolated_differential_zero_of_reference_index (c j) (hc j) F₁ (v j)
      (hv j).1 (hv j).2.1 ⟨hs,hx⟩ ((hv j).2.2 _ hq hv0)] with y hy hy0
    exact hy ((hzb y).mp hy0)
  have hAll := surfaceNoncritical_of_boundary_segment_of_isolated_nonflat_indices
    o lb hlb a b ha hb hra hrb (fun x => (hza x).not.mpr (hF₀nc x)) hx₀
    ((hzb x₀).not.mpr hb₀) (fun x hx h0 _ => hiso x hx h0) hBoundary
    (fun x hx _ => hIndex x hx)
  exact fun x => (hzb x).not.mp (hAll x)

end PLaplaceGenus

#print axioms PLaplaceGenus.isolated_differential_zero_of_reference_index
#print axioms PLaplaceGenus.exists_interior_developingCovector_ne_zero
#print axioms PLaplaceGenus.surfaceCommonTrace_noncritical_of_actual_indices_and_signed_read
