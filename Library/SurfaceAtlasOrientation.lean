import SurfaceAtlasIdentity
import SurfacePositivePreferredOrientation
import SurfaceDevelopingOrientationSign

noncomputable section

open Function TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓡 2

variable {M : Type*} [top : TopologicalSpace M]
    {a b : ChartedSpace H M}
    [ha : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top a]
    [hb : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top b]

local notation "Max(" cs ")" => @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top cs

/-- If the same developing map reads positively in both presentations,
the identity map transports the given orientations. -/
theorem surfaceAtlasIdentity_isOrientationPreservingAt
    (hAtlas : Max(a) = Max(b))
    (oₐ : letI := a; letI := ha; Manifold.Orientation HS M (Fin 2))
    (oᵦ : letI := b; letI := hb; Manifold.Orientation HS M (Fin 2))
    (κ : M → E) (x : M)
    (hₐ : letI := a; letI := ha
      Manifold.Orientation.IsOrientationPreservingAt oₐ standardDevelopingOrientation κ x)
    (hᵦ : letI := b; letI := hb
      Manifold.Orientation.IsOrientationPreservingAt oᵦ standardDevelopingOrientation κ x) :
    let ma : @IsManifold ℝ _ _ _ _ _ _ HS 1 M top a := by
      let _ : ChartedSpace H M := a
      let _ : IsManifold HS ∞ M := ha
      infer_instance
    let mb : @IsManifold ℝ _ _ _ _ _ _ HS 1 M top b := by
      let _ : ChartedSpace H M := b
      let _ : IsManifold HS ∞ M := hb
      infer_instance
    @Manifold.Orientation.IsOrientationPreservingAt E H M _ _ _ HS top a _
      E H M _ _ _ HS top b _ (Fin 2) _ ma mb oₐ oᵦ id x := by
  intro ma mb
  have hMD := @ContMDiff.mdifferentiableAt ℝ _ _ _ _ _ _ HS M top a _ _ _ _ _ HS M top b
    id x ∞ (@contMDiff_surfaceAtlasIdentity M top a b ha hb hAtlas) (by simp)
  exact @Manifold.Orientation.IsOrientationPreservingAt.of_comp E H M _ _ _ HS top a _
    E H M _ _ _ HS top b _ E E E _ _ _ IE _ _ _ (Fin 2) _
    ma mb inferInstance oₐ oᵦ standardDevelopingOrientation id κ x hᵦ hₐ hMD

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceAtlasIdentity_isOrientationPreservingAt
