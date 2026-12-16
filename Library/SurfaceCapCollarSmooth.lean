import SurfaceCapCollarChart
import BoundaryCapSmoothPolar
import BoundaryCapParametrizationDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Function Metric TauCeti Topology TauCeti.EuclideanHalfSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceExtension

local notation "H₂" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "I₁" => (𝓡 1)
local notation "IC" => 𝓘(ℝ,ℂ)

variable {M : Type} [TopologicalSpace M] 
  [ChartedSpace H₂ M] [IsManifold HS ∞ M]


local instance : IsManifold I₁ ∞ (Boundary M) := isManifold_boundary M

variable (d : Data M) (e : ConnectedComponents (Boundary M) → C(Circle,(Boundary M)))

/-- The original inward collar agrees with the enlarged disk coordinate
through a smooth local diffeomorphism on the open overlap. -/
theorem isLocalDiffeomorphAt_capCollarPoint (i : ConnectedComponents (Boundary M))
    (he : IsLocalDiffeomorph I₁ I₁ ∞ (e i)) {z : ℂ}
    (hz : 1 < ‖z‖) (hR : ‖z‖ < 1 + d.a/2) :
    IsLocalDiffeomorphAt IC HS ∞ (capCollarPoint d e i) z := by
  have hp := capPolar.isLocalDiffeomorphAt _ _ _ (x := z) hz
  have hprod := (he (capDirection z)).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph (normalRay (‖z‖-1)))
  have hc := d.e.isLocalDiffeomorphAt _ _ _
    (capCollarPoint_source d e i hz.le hR.le)
  exact hp.comp (hg := hprod.comp (hg := hc))

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.isLocalDiffeomorphAt_capCollarPoint
