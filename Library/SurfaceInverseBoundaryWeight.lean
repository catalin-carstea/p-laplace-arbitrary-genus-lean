import SurfaceInverseUniquenessCaller
import SurfaceHalfPlaneResponse

/-!
# Theorem A.1: boundary determination of the conformal weight

Equal weak linear Dirichlet-to-Neumann maps force equal chart determinants,
hence equal conformal weights `√det C`, on every inner boundary window. This is
the first boundary-determination step inside the Henkin–Santacesaria core
(Kohn–Vogelius type), obtained from `surfaceDensity_boundary_det_eq_of_weakDN`
with the reference metric of step B0.
-/

open Set
open scoped Manifold ContDiff

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

set_option maxHeartbeats 1600000 in
/-- Equal weak linear DN maps give equal chart determinants on the boundary. -/
theorem boundary_det_eq_of_sameWeakLinearDN [CompactSpace M]
    (C₁ C₂ : SurfaceConductivityDensity c) (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (j : ι) {y : ℝ} (hy : y ∈ (c j).innerBoundaryWindow) :
    (C₁.coeff j (chartProductCoordinates.symm (0, y))).det =
      (C₂.coeff j (chartProductCoordinates.symm (0, y))).det := by
  obtain ⟨ρ, hρ, H₁, H₂, Λ, hH₁, hH₂, hΛ₁, hΛ₂⟩ := hDN
  exact surfaceDensity_boundary_det_eq_of_weakDN hc horient C₁ C₂
    (exists_surfaceMetricInCharts hc).some ρ hρ H₁ H₂ Λ hH₁ hH₂ hΛ₁ hΛ₂ j hy

/-- Equal weak linear DN maps give equal conformal weights `√det C` on the
boundary. -/
theorem boundary_weight_eq_of_sameWeakLinearDN [CompactSpace M]
    (C₁ C₂ : SurfaceConductivityDensity c) (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (j : ι) {y : ℝ} (hy : y ∈ (c j).innerBoundaryWindow) :
    Real.sqrt (C₁.coeff j (chartProductCoordinates.symm (0, y))).det =
      Real.sqrt (C₂.coeff j (chartProductCoordinates.symm (0, y))).det := by
  rw [boundary_det_eq_of_sameWeakLinearDN hc horient C₁ C₂ hDN j hy]

end PLaplaceGenus

#print axioms PLaplaceGenus.boundary_det_eq_of_sameWeakLinearDN
#print axioms PLaplaceGenus.boundary_weight_eq_of_sameWeakLinearDN
