import SurfaceDevelopingChartDensityAdjoint
import SurfaceDevelopingTransport
import SurfaceHolderApproximationGeometry

noncomputable section

open Filter Set Function
open scoped BigOperators ContDiff Manifold Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "SB" => (𝓡∂ 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SB ∞ M]

variable (κ : M → E) (hκ : ContMDiff SB 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv SB 𝓘(ℝ, E) κ x))
  (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hdet : ∀ q ∈ c.domain, 0 < (euclideanJacobian (fderiv ℝ (κ ∘ c.coordinates.symm) q)).det)

local notation "J" => surfaceDevelopingAreaDensity κ c
local notation "B" => surfaceDevelopingDualChartVector κ c

include hc hκ hImm hdet in
/-- The divergence of the vector of a developing direction multiplied by a
scalar density, in the Euclidean coordinates of the surface chart. -/
theorem surfaceDevelopingChartDiv_density_read_fderiv
    {f : E → ℝ} {q : E} (hq : q ∈ c.domain) (hf : DifferentiableAt ℝ f q) (i : Fin 2) :
    surfaceDevelopingChartDiv κ c i (fun y => J y * f y) q =
      J q * fderiv ℝ f q (B i q) := by
  have hN := c.domain.isOpen.mem_nhds hq
  have hJ := (((contDiffOn_surfaceDevelopingAreaDensity κ hκ c hc hdet) q hq).contDiffAt
    hN).differentiableAt (by simp)
  have hB := (((contDiffOn_surfaceDevelopingDualChartVector κ hκ hImm c hc i) q hq).contDiffAt
    hN).differentiableAt (by simp)
  have hEq : (fun y => (J y * f y) • B i y) = (fun y => f y • (J y • B i y)) := by
    funext y
    rw [smul_smul, mul_comm]
  have hJB : DifferentiableAt ℝ (fun y => J y • B i y) q := hJ.smul hB
  rw [surfaceDevelopingChartDiv, hEq, coordinateDivergence_smul_of_differentiableAt hf hJB,
    coordinateDivergence_surfaceDevelopingArea_smul_dualChartVector κ hκ c hc hdet i hq,
    mul_zero, add_zero, map_smul, smul_eq_mul]

/-- In the actual chart, this is the flat conductivity flux written in the
two vectors dual to the developing coframe. -/
def surfaceDevelopingChartFlux (u : E → ℝ) (q : E) : E :=
  ∑ i : Fin 2, (J q * fderiv ℝ u q (B i q)) • B i q

private theorem coordinateDivergence_add_of_differentiableAt
    {V W : E → E} {q : E} (hV : DifferentiableAt ℝ V q) (hW : DifferentiableAt ℝ W q) :
    coordinateDivergence (V + W) q = coordinateDivergence V q + coordinateDivergence W q := by
  rw [coordinateDivergence_eq_sum, coordinateDivergence_eq_sum, coordinateDivergence_eq_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let proj : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := ((proj.differentiableAt.comp q hV).hasFDerivAt.add
    (proj.differentiableAt.comp q hW).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (V y + W y) i) q (e i) = _
  rw [show (fun y => (V y + W y) i) = (proj ∘ V) + (proj ∘ W) from rfl, h]
  rfl

include hc hκ hImm hdet in
/-- The divergence of the adapted flux is the area density times the sum
of the two squared developing derivatives. -/
theorem coordinateDivergence_surfaceDevelopingChartFlux {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u c.domain) {q : E} (hq : q ∈ c.domain) :
    coordinateDivergence (surfaceDevelopingChartFlux κ c u) q =
      J q * ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ u y (B i y)) q (B i q) := by
  let Du (i : Fin 2) (y : E) := fderiv ℝ u y (B i y)
  let V (i : Fin 2) (y : E) := (J y * Du i y) • B i y
  have hJ := contDiffOn_surfaceDevelopingAreaDensity κ hκ c hc hdet
  have hB := contDiffOn_surfaceDevelopingDualChartVector κ hκ hImm c hc
  have hDu (i : Fin 2) : ContDiffOn ℝ ∞ (Du i) c.domain :=
    (hu.fderiv_of_isOpen c.domain.isOpen (by simp)).clm_apply (hB i)
  have hd (i : Fin 2) : DifferentiableAt ℝ (Du i) q :=
    ((hDu i q hq).contDiffAt (c.domain.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have hv (i : Fin 2) : DifferentiableAt ℝ (V i) q :=
    (((hJ.mul (hDu i)).smul (hB i) q hq).contDiffAt
      (c.domain.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have hV (i : Fin 2) : coordinateDivergence (V i) q = J q * fderiv ℝ (Du i) q (B i q) :=
    surfaceDevelopingChartDiv_density_read_fderiv κ hκ hImm c hc hdet hq (hd i) i
  rw [show surfaceDevelopingChartFlux κ c u = V 0 + V 1 by
    funext y
    exact Fin.sum_univ_two (fun i => V i y)]
  rw [coordinateDivergence_add_of_differentiableAt (hv 0) (hv 1), hV 0, hV 1, Fin.sum_univ_two,
    mul_add]


include hκ hImm hc in
/-- Chart readout for a developing derivative of a function smooth only
on the surface interior. -/
theorem surfaceDevelopingDualDerivative_read_fderiv_of_contMDiffOn_interior [CompactSpace M]
    {f : M → ℝ} (hf : ContMDiffOn SB 𝓘(ℝ, ℝ) ∞ f ((SB).interior M))
    {q : E} (hq : q ∈ c.domain) (i : Fin 2) :
    surfaceDevelopingDualDerivative κ i f (c.coordinates.symm q) =
      fderiv ℝ (f ∘ c.coordinates.symm) q (B i q) := by
  have hqcl := c.domain_subset_coordinateClosure hc hq
  have hN := c.domain.isOpen.mem_nhds hq
  have hx : c.coordinates.symm q ∈ (SB).interior M := by
    have hqi : q ∈ c.coordinates '' (c.source ∩ (SB).interior M) := by
      rw [c.coordinates_image_source_interior hc]
      exact hq
    obtain ⟨x, hx, rfl⟩ := hqi
    rw [c.coordinates.left_inv (by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.source_subset hx.1)]
    exact hx.2
  obtain ⟨g, hg⟩ := exists_surfaceCompactSmoothTest_eventuallyEq
    ((SB).isOpen_interior (n := ∞) (by simp)) hf hx
  have hC : ContinuousAt c.coordinates.symm q :=
    ((c.chart.continuousOn_extend_symm.mono (fun _ hy =>
      c.coordinateClosure_subset_extendedTarget (c.domain_subset_coordinateClosure hc hy))) q hq).continuousAt hN
  have he := (surfaceDevelopingDualDerivative_eventuallyEq hg κ i).eq_of_nhds
  rw [← he, surfaceDevelopingDualDerivative_eq_chart κ hκ hImm g.val c hc i hqcl,
    surfaceDevelopingDualChartDerivative_eq_fderiv κ g.property.1 c hc i hq,
    (hg.comp_tendsto hC.tendsto).fderiv_eq]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.coordinateDivergence_surfaceDevelopingChartFlux
#print axioms PLaplaceGenus.surfaceDevelopingDualDerivative_read_fderiv_of_contMDiffOn_interior
