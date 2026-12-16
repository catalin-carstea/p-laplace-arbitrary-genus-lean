import SurfaceFlatImmersionRank
import SurfaceDevelopingDualSkew
import Mathlib.Topology.Order.ExtrClosure

noncomputable section

set_option maxHeartbeats 1600000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open Matrix Set TauCeti Topology
open scoped ContDiff Manifold

namespace PLaplaceGenus

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)

/-- The orientation of the developing determinant extends to the physical
face by continuity and full rank of the same manifold derivative. -/
theorem surfaceDevelopingJacobian_pos_closed_core
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Function.Injective (mfderiv HS IE κ x))
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M)
    (hPos : ∀ q ∈ c.domain, 0 < (fderiv ℝ (κ ∘ c.coordinates.symm) q).det)
    (q : E) (hq : q ∈ c.coordinateClosure) :
    0 < (surfaceDevelopingJacobian κ c q).det := by
  let d (z : E) := (surfaceDevelopingJacobian κ c z).det
  have hJac := continuousOn_surfaceDevelopingJacobian κ hκ c hc
  have hd : ContinuousOn d c.coordinateClosure := continuous_id.matrix_det.comp_continuousOn hJac
  have hCl : c.coordinateClosure = closure (c.domain : Set E) := c.coordinateClosure_eq_closure_domain hc
  have hClq : q ∈ closure (c.domain : Set E) := (congrArg (fun S : Set E => q ∈ S) hCl).mp hq
  have hN : 0 ≤ d q :=
    ContinuousWithinAt.closure_le hClq continuousWithinAt_const
      ((hd q hq).mono (c.domain_subset_coordinateClosure hc)) (fun z hz => by
        change 0 ≤ (surfaceDevelopingJacobian κ c z).det
        rw [surfaceDevelopingJacobian_eq_fderiv κ hκ c hc hz,euclideanJacobian,LinearMap.det_toMatrix]
        exact (hPos z hz).le)
  exact lt_of_le_of_ne hN (surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv κ hκ hImm c hc hq).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingJacobian_pos_closed_core
