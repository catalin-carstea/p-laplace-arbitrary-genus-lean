import Topology.WolffSmoothDevelopingCoframe
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential

noncomputable section

open Function Set Bundle TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {Q H N P : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] [TopologicalSpace H] {I : ModelWithCorners ℝ Q H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Restrict an existing ambient embedding along the open subtype;
its coordinate values are exactly the original Euclidean values. -/
def restrictSlowEmbedding [I.Boundaryless] (e : SmoothEmbedding I 𝓘(ℝ, P) ∞ N P)
    (W : Opens N) : SmoothEmbedding I 𝓘(ℝ, P) ∞ W P := by
  let f : W → P := e ∘ Subtype.val
  have hW : Manifold.IsSmoothEmbedding I I ∞ (Subtype.val : W → N) :=
    Manifold.IsSmoothEmbedding.of_opens W
  have hf : ContMDiff I 𝓘(ℝ, P) ∞ f := e.contMDiff.comp hW.contMDiff
  have hF (x : W) : Injective (mfderiv I 𝓘(ℝ, P) f x) := by
    rw [mfderiv_comp x (e.contMDiff.mdifferentiableAt (by simp))
      (hW.contMDiff.mdifferentiableAt (by simp))]
    exact (e.isImmersion.mfderiv_injective (by simp) x.val).comp
      (hW.isImmersion.mfderiv_injective (by simp) x)
  exact SmoothEmbedding.ofIsSmoothEmbedding f
    ⟨hf.isImmersion_of_injective_mfderiv (by simp) hF, e.isEmbedding.comp hW.isEmbedding⟩

omit [FiniteDimensional ℝ Q] in
theorem restrictSlowEmbedding_apply [I.Boundaryless] (e : SmoothEmbedding I 𝓘(ℝ, P) ∞ N P)
    (W : Opens N) (x : W) : restrictSlowEmbedding e W x = e x.val := rfl

/-- The smooth inverse developing coframe in the same tangent bundle
and target basis used by the ambient recursion. -/
theorem exists_smooth_inverseDevelopingFrame [I.Boundaryless]
    {ι : Type*} (a : ι → Q) (κ : N → Q) (hκ : ContMDiff I 𝓘(ℝ, Q) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I 𝓘(ℝ, Q) κ x)) :
    ∃ X : (i : ι) → (x : N) → TangentSpace I x,
      (∀ i x, mfderiv I 𝓘(ℝ, Q) κ x (X i x) = a i) ∧
      (∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle I N))) := by
  let X (i : ι) (x : N) : TangentSpace I x := invFun (mfderiv I 𝓘(ℝ, Q) κ x) (a i)
  refine ⟨X, ?_, ?_⟩
  · intro i x
    exact rightInverse_invFun (LinearMap.injective_iff_surjective.mp (hImm x)) (a i)
  · intro i
    exact contMDiffOn_univ.mp (contMDiffOn_inverseDevelopingVector κ hκ isOpen_univ
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun x _ => hImm x) (a i))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.restrictSlowEmbedding
#print axioms PLaplaceGenus.Wolff.exists_smooth_inverseDevelopingFrame
