import SurfacePositivePreferredAtlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

variable {M : Type*} [top : TopologicalSpace M]
    {a b : ChartedSpace H M}
    [ha : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top a]
    [hb : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top b]

local notation "Max(" cs ")" => @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top cs

include ha hb

/-- The identity is smooth between two preferred-chart presentations of
the same maximal smooth atlas. -/
theorem contMDiff_surfaceAtlasIdentity (hAtlas : Max(a) = Max(b)) :
    @ContMDiff ℝ _ _ _ _ _ _ HS M top a _ _ _ _ _ HS M top b ∞ (id : M → M) := by
  intro x
  let e := @chartAt H _ M top a x
  let d := @chartAt H _ M top b x
  have he : e ∈ Max(a) := by
    let _ : ChartedSpace H M := a
    let _ : IsManifold HS ∞ M := ha
    exact IsManifold.chart_mem_maximalAtlas (I := HS) (n := ∞) x
  have hd : d ∈ Max(a) := by
    rw [hAtlas]
    let _ : ChartedSpace H M := b
    let _ : IsManifold HS ∞ M := hb
    exact IsManifold.chart_mem_maximalAtlas (I := HS) (n := ∞) x
  have hx : x ∈ e.source := @mem_chart_source H M _ top a x
  have hy : x ∈ d.source := @mem_chart_source H M _ top b x
  have hq : e.extend HS x ∈ ((HS).extendCoordChange e d).source := by
    rw [← e.extend_image_source_inter]
    exact mem_image_of_mem _ ⟨hx,hy⟩
  refine (@contMDiffAt_iff ℝ _ _ _ _ _ _ HS M top a _ _ _ _ _ HS M top b ∞ id x).2
    ⟨continuousAt_id,?_⟩
  change ContDiffWithinAt ℝ ∞ ((HS).extendCoordChange e d) (range HS) (e.extend HS x)
  let _ : ChartedSpace H M := a
  let _ : IsManifold HS ∞ M := ha
  exact (HS).contDiffWithinAt_extendCoordChange he hd hq

/-- The two chart presentations are related by a diffeomorphism whose
underlying equivalence is the identity on the original surface. -/
def surfaceAtlasIdentity (hAtlas : Max(a) = Max(b)) :
    @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ HS HS M top a M top b ∞ := by
  exact @Diffeomorph.mk ℝ _ _ _ _ _ _ _ _ _ _ _ HS HS M top a M top b ∞
    (Equiv.refl M) (@contMDiff_surfaceAtlasIdentity M top a b ha hb hAtlas)
    (@contMDiff_surfaceAtlasIdentity M top b a hb ha hAtlas.symm)

/-- The physical boundary is the same subset in both presentations. -/
theorem boundary_eq_of_surfaceMaximalAtlas_eq (hAtlas : Max(a) = Max(b)) :
    @ModelWithCorners.boundary ℝ _ _ _ _ _ _ HS M top a =
      @ModelWithCorners.boundary ℝ _ _ _ _ _ _ HS M top b := by
  have h := @Diffeomorph.preimage_boundary ℝ _ _ _ _ _ _ HS M top a _ _ _ _ _ HS M top b
    ∞ (by simp) (@surfaceAtlasIdentity M top a b ha hb hAtlas)
  exact h.symm

end PLaplaceGenus

#print axioms PLaplaceGenus.contMDiff_surfaceAtlasIdentity
#print axioms PLaplaceGenus.surfaceAtlasIdentity
#print axioms PLaplaceGenus.boundary_eq_of_surfaceMaximalAtlas_eq
