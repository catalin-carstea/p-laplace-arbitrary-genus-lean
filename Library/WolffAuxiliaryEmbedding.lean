import SurfaceDoubleAmbientMap
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceExtension

open SurfaceDouble

local notation "SI" => (𝓡 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The signed extension inherits a smooth Euclidean embedding from
the actual compact double. -/
theorem Data.exists_smoothEmbedding_extension (d : Data M) :
    ∃ n : ℕ, let P := EuclideanSpace ℝ (Fin n)
      Nonempty (SmoothEmbedding SI 𝓘(ℝ, P) ∞ d.Space P) := by
  obtain ⟨n,⟨e⟩⟩ := SmoothEmbedding.exists_nonempty_euclidean_of_compact
    (I := SI) (M := SurfaceDouble.Space d)
  let P := EuclideanSpace ℝ (Fin n)
  let f : d.Space → P := e ∘ ambientMap d
  have hLocal := ambientMap_isLocalDiffeomorph d
  have hOpen := hLocal.isLocalHomeomorph.isOpenEmbedding_of_injective (ambientMap_injective d)
  have hSmooth : ContMDiff SI 𝓘(ℝ, P) ∞ f := e.contMDiff.comp hLocal.contMDiff
  have hImm (x : d.Space) : Injective (mfderiv SI 𝓘(ℝ, P) f x) := by
    rw [mfderiv_comp x (e.contMDiff.mdifferentiableAt (by simp))
      (hLocal.contMDiff.mdifferentiableAt (by simp))]
    exact (e.isImmersion.mfderiv_injective (by simp) (ambientMap d x)).comp
      ((hLocal.mfderivToContinuousLinearEquiv (by simp) x).injective)
  exact ⟨n,⟨SmoothEmbedding.ofIsSmoothEmbedding f
    ⟨hSmooth.isImmersion_of_injective_mfderiv (by simp) hImm,e.isEmbedding.comp hOpen.isEmbedding⟩⟩⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_smoothEmbedding_extension
