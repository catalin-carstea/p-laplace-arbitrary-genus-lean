import SurfaceChartPullback
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Diffeomorph

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SmoothPartitionOfUnity

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]

/-- Pull a smooth partition of unity back by a smooth diffeomorphism of bordered surfaces. -/
def pullbackSurface (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) N univ)
    (e : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ N) :
    SmoothPartitionOfUnity ι (𝓡∂ 2) M univ where
  toFun i := ⟨(ρ i) ∘ e, (ρ i).contMDiff.comp e.contMDiff⟩
  locallyFinite' := ρ.locallyFinite.preimage_continuous e.continuous
  nonneg' i x := ρ.nonneg i (e x)
  sum_eq_one' x _ := ρ.sum_eq_one (mem_univ (e x))
  sum_le_one' x := ρ.sum_le_one (e x)

variable (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) N univ)
  (e : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ N)

@[simp] theorem pullbackSurface_apply (i : ι) (x : M) :
    ρ.pullbackSurface e i x = ρ i (e x) := rfl

theorem pullbackSurface_isSubordinate {U : ι → Set N} (hρ : ρ.IsSubordinate U) :
    (ρ.pullbackSurface e).IsSubordinate (fun i => e ⁻¹' U i) := by
  intro i
  change tsupport ((ρ i) ∘ e.toHomeomorph) ⊆ e.toHomeomorph ⁻¹' U i
  rw [tsupport_comp_eq_preimage (ρ i) e.toHomeomorph]
  exact preimage_mono (hρ i)

end SmoothPartitionOfUnity

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N]

theorem pullbackChart_innerSource_cover (c : ι → RelativelyCompactSurfaceChart N)
    (e : M ≃ₜ N) (hcover : (⋃ i, (c i).innerSource) = univ) :
    (⋃ i, ((c i).pullbackChart e).innerSource) = univ := by
  simp only [pullbackChart_innerSource, ← preimage_iUnion, hcover, preimage_univ]

end PLaplaceGenus.RelativelyCompactSurfaceChart
